import MixedFeed

/-!
# Synchronizing an instruction trace with changing worker state

The state S may include a second memory and an accumulator. It is
passed from the return of one call to the entry of the next, and is
unchanged across the instruction stretches of the counter.
-/
namespace DFVS.Flat.TicketLoop
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words WritesIn)
open Mixed (atPC ticks)

variable {A B S : Type} {step : S → B → S → Prop} {u v z : S}
  {w i d e δ hi n : ℕ} {M N : Mem} {R : List ℕ} {xs : List A}

/-- A chain of transactions consuming a specified list. -/
inductive Chain (step : S → B → S → Prop) : S → List B → S → Prop where
  | nil {s : S} : Chain step s [] s
  | cons {s t u : S} {x : B} {xs : List B} (first : step s x t)
      (tail : Chain step t xs u) : Chain step s (x::xs) u

theorem Chain.split {L K : List B} (h : Chain step u (L++K) v) :
    ∃ z, Chain step u L z ∧ Chain step z K v := by
  induction L generalizing u with
  | nil => exact ⟨_,.nil,h⟩
  | cons x L ih =>
    cases h with
    | cons first tail =>
      obtain ⟨z,a,b⟩ := ih tail
      exact ⟨z,.cons first a,b⟩

theorem Chain.single {x : B} (h : Chain step u [x] v) : step u x v := by
  cases h with
  | cons first tail => cases tail; exact first

/-- A visit at PC zero processes a block of logical inputs and may
change both the worker state and the memory above the counter. -/
inductive Interleaved (w d e δ : ℕ) (enc : A → List ℕ) (expand : A → List B)
    (port : Mem → Mem → S → A → S → Prop) :
    State 7 → State 7 → S → List B → S → ℕ → Prop where
  | visit {M N : Mem} {j x : ℕ} {a : A} {u v : S}
      (len : d+(enc a).length = e) (held : Block.HoldsList d (enc a) M)
      (call : port M N u a v) (words : Words w N)
      (back : Next w Mixed.program (atPC 0 N d e δ j x) (atPC 1 N d e δ e x)) :
      Interleaved w d e δ enc expand port (atPC 0 M d e δ j x) (atPC 1 N d e δ e x)
        u (expand a) v 1
  | dec {M : Mem} {j x y : ℕ} {u : S}
      (go : Runs w Mixed.program (atPC 1 M d e δ (j+1) x)
        (atPC 0 (Function.update M j y) d e δ j y) 7) :
      Interleaved w d e δ enc expand port (atPC 1 M d e δ (j+1) x)
        (atPC 0 (Function.update M j y) d e δ j y) u [] u 7
  | roll {M : Mem} {j x y : ℕ} {u : S}
      (go : Runs w Mixed.program (atPC 1 M d e δ (j+1) x)
        (atPC 1 (Function.update M j y) d e δ j y) 8) :
      Interleaved w d e δ enc expand port (atPC 1 M d e δ (j+1) x)
        (atPC 1 (Function.update M j y) d e δ j y) u [] u 8
  | seq {s t r : State 7} {l k : List B} {a b : ℕ} {u v z : S}
      (left : Interleaved w d e δ enc expand port s t u l v a)
      (right : Interleaved w d e δ enc expand port t r v k z b) :
      Interleaved w d e δ enc expand port s r u (l++k) z (a+b)

variable {enc : A → List ℕ} {expand : A → List B}
  {port : Mem → Mem → S → A → S → Prop} {act : Mem → Mem → A → Prop}

theorem Interleaved.bounded {s t : State 7} {ys : List B}
    (h : Interleaved w d e δ enc expand port s t u ys v n) (hs : s.data.Bounded w) :
    t.data.Bounded w := by
  induction h with
  | visit _ _ _ hn back => exact back.bounded ⟨hs.1,hn⟩
  | dec go | roll go => exact go.bounded hs
  | seq _ _ hl hr => exact hr (hl hs)

theorem sync {s t : State 7} (tr : Mixed.Trace w d e δ enc act s t xs n)
    (lift : ∀ M N u a v, Block.HoldsList d (enc a) M → act M N a →
      Chain step u (expand a) v → port M N u a v)
    (chain : Chain step u (xs.flatMap expand) v) :
    Interleaved w d e δ enc expand port s t u (xs.flatMap expand) v n := by
  induction tr generalizing u v with
  | visit len held call hn back =>
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil] at chain ⊢
    exact .visit len held (lift _ _ _ _ _ held call chain) hn back
  | dec _ _ go => cases chain; exact .dec go
  | roll _ _ go => cases chain; exact .roll go
  | seq _ _ hl hr =>
    rw [List.flatMap_append] at chain ⊢
    obtain ⟨z,a,b⟩ := chain.split
    exact (hl a).seq (hr b)

/-- The load, copy, interleaved calls and final halt share one memory.
The interval for this invocation starts at i, including all callees. -/
structure Series (w i d hi : ℕ) (enc : A → List ℕ) (expand : A → List B)
    (port : Mem → Mem → S → A → S → Prop) (M N : Mem) (R : List ℕ)
    (u : S) (ys : List B) (v : S) : Prop where
  words : Words w N
  frame : WritesIn M N i hi
  trace :
    let e := d+R.length
    ∃ P Q y, MixedFeed.Loaded w i M P R ∧ Copy.Copied w P Q i d R ∧
      (Mixed.entry Q i d R.length).data.Bounded w ∧
      Interleaved w d e (d-i) enc expand port (Mixed.entry Q i d R.length)
        (atPC 1 N d e (d-i) d y) u ys v (ticks R) ∧
      run w Mixed.program 2 (atPC 1 N d e (d-i) d y) = some (1,2)

theorem series (tr : MixedFeed.Done w i d hi enc act M N R xs)
    (lift : ∀ M N u a v, Block.HoldsList d (enc a) M → act M N a →
      Chain step u (expand a) v → port M N u a v)
    (chain : Chain step u (xs.flatMap expand) v) :
    Series w i d hi enc expand port M N R u (xs.flatMap expand) v := by
  obtain ⟨P,feed,go⟩ := tr.trace
  obtain ⟨Q,y,copy,hq,loop,halt⟩ := go.trace
  exact ⟨tr.words,tr.frame,P,Q,y,feed,copy,hq,sync loop lift chain,halt⟩

end DFVS.Flat.TicketLoop

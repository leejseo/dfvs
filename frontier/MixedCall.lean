import Mixed

/-!
# Invoking a second enumeration in the visit slot

A caller stores its rows below the workspace of its callee. Induction
on the actual counter walk interleaves the calls in that same memory.
A callee can leave different words in its own workspace on every visit.
-/
namespace DFVS.Flat.Mixed
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words WritesIn Keep)

variable {A : Type} {w i d e δ j t hi : ℕ} {M N : Mem}
  {L : List (List ℕ)} {R : List ℕ}
  {enc : A → List ℕ} {act : Mem → Mem → A → Prop}

/-- The two calls to `Runs` in a digit transition cover the decrement
and the carry cases. A visit presents the full encoded value to the
callee, then executes the reset on the returned memory. -/
inductive Trace (w d e δ : ℕ) (enc : A → List ℕ) (act : Mem → Mem → A → Prop) :
    State 7 → State 7 → List A → ℕ → Prop where
  | visit {M N : Mem} {j x : ℕ} {a : A} (len : d+(enc a).length = e)
      (held : Block.HoldsList d (enc a) M) (call : act M N a) (words : Words w N)
      (back : Next w program (atPC 0 N d e δ j x) (atPC 1 N d e δ e x)) :
      Trace w d e δ enc act (atPC 0 M d e δ j x) (atPC 1 N d e δ e x) [a] 1
  | dec {M : Mem} {j x t : ℕ} (lo : d ≤ j) (lt : j < e)
      (go : Runs w program (atPC 1 M d e δ (j+1) x)
        (atPC 0 (Function.update M j t) d e δ j t) 7) :
      Trace w d e δ enc act (atPC 1 M d e δ (j+1) x)
        (atPC 0 (Function.update M j t) d e δ j t) [] 7
  | roll {M : Mem} {j x m : ℕ} (lo : d ≤ j) (lt : j < e)
      (go : Runs w program (atPC 1 M d e δ (j+1) x)
        (atPC 1 (Function.update M j m) d e δ j m) 8) :
      Trace w d e δ enc act (atPC 1 M d e δ (j+1) x)
        (atPC 1 (Function.update M j m) d e δ j m) [] 8
  | seq {s t u : State 7} {l r : List A} {a b : ℕ}
      (left : Trace w d e δ enc act s t l a) (right : Trace w d e δ enc act t u r b) :
      Trace w d e δ enc act s u (l++r) (a+b)

theorem Trace.bounded {s u : State 7} {xs : List A} (h : Trace w d e δ enc act s u xs t)
    (hs : s.data.Bounded w) : u.data.Bounded w := by
  induction h with
  | visit _ _ _ hn back => exact back.bounded ⟨hs.1,hn⟩
  | dec _ _ go | roll _ _ go => exact go.bounded hs
  | seq _ _ hl hr => exact hr (hl hs)

private def swapMem (s : State 7) (M : Mem) : State 7 := ⟨s.pc,⟨s.data.regs,M⟩⟩

private theorem keep_change (h : Keep M N 0 e) (x : ℕ) :
    Keep (Function.update M j x) (Function.update N j x) 0 e := by
  intro z l r
  by_cases he : z = j
  · subst z; simp
  rw [Function.update_of_ne he,Function.update_of_ne he,h _ l r]

private theorem words_change (hm : Words w M) (ht : Fits w t) :
    Words w (Function.update M j t) := by
  intro z
  by_cases he : z = j
  · subst z; simpa using ht
  rw [Function.update_of_ne he]
  exact hm _

private theorem replay {s u : State 7} (h : Walk w d e δ s u L t)
    (hcall : ∀ M a, Words w M → Block.HoldsList d (enc a) M →
      ∃ N, act M N a ∧ Words w N ∧ WritesIn M N e hi)
    (ys : List A) (hl : ys.map enc = L) (hm : Words w M) (hs : Keep s.data.mem M 0 e) :
    ∃ N, Trace w d e δ enc act (swapMem s M) (swapMem u N) ys t ∧
      Words w N ∧ Keep u.data.mem N 0 e ∧ ∀ z, e ≤ z → hi ≤ z → N z = M z := by
  induction h generalizing M ys with
  | @visit P j x row len held =>
    obtain _|⟨a,_|⟨b,xs⟩⟩ := ys <;> try solve | simp at hl
    obtain rfl := (List.cons.inj hl).1
    have hr : Block.HoldsList d (enc a) M :=
      held.frame (fun z _ r => hs z (Nat.zero_le _) (by omega))
    obtain ⟨N,call,wn,fr⟩ := hcall M a hm hr
    exact ⟨N,.visit len hr call wn present,wn,hs.trans (fr.keep (.inl le_rfl)),
      fun z _ l => fr z (.inr l)⟩
  | @dec P j x t lo lt hf hk ht =>
    have he : M j = t+1 := (hs j (Nat.zero_le _) lt).trans hk
    have hy := List.map_eq_nil_iff.mp hl
    subst ys
    exact ⟨Function.update M j t,.dec lo lt (lower lo hf he ht),words_change hm ht,
      keep_change hs t,fun z l _ => Function.update_of_ne (by omega) _ _⟩
  | @roll P j x m lo lt sep hf hk hr =>
    have he : M j = 0 := (hs j (Nat.zero_le _) lt).trans hk
    have hu : M (j-δ) = m := (hs _ (Nat.zero_le _) (by omega)).trans hr
    have hy := List.map_eq_nil_iff.mp hl
    subst ys
    exact ⟨Function.update M j m,.roll lo lt (carry lo hf he hu),
      words_change hm (hu ▸ hm (j-δ)),keep_change hs m,
      fun z l _ => Function.update_of_ne (by omega) _ _⟩
  | @seq s v u l r a b _ _ left right =>
    have h₁ : (ys.take l.length).map enc = l := by rw [List.map_take,hl,List.take_left]
    have h₂ : (ys.drop l.length).map enc = r := by rw [List.map_drop,hl,List.drop_left]
    obtain ⟨P,first,wp,hp,fp⟩ := left _ h₁ hm hs
    obtain ⟨N,last,wn,hn,fn⟩ := right _ h₂ wp hp
    have go := first.seq last
    rw [List.take_append_drop] at go
    exact ⟨N,go,wn,hn,fun z l r => (fn _ l r).trans (fp _ l r)⟩

structure Called (w i d hi : ℕ) (enc : A → List ℕ) (act : Mem → Mem → A → Prop)
    (M N : Mem) (R : List ℕ) (xs : List A) : Prop where
  words : Words w N
  frame : WritesIn M N d hi
  restored : Block.HoldsList d R N
  trace :
    let e := d+R.length
    ∃ P y, Copy.Copied w M P i d R ∧ (entry P i d R.length).data.Bounded w ∧
      Trace w d e (d-i) enc act (entry P i d R.length) (atPC 1 N d e (d-i) d y) xs (ticks R) ∧
      run w program 2 (atPC 1 N d e (d-i) d y) = some (1,2)

/-- The address `hi` bounds both rows and all callees' writes. -/
theorem invoke (hm : Words w M) (ho : Fits w 1) (hf : Fits w (d+R.length))
    (sep : i+R.length ≤ d) (hr : Block.HoldsList i R M)
    (hb : d+R.length ≤ hi)
    (hcall : ∀ M a, Words w M → Block.HoldsList d (enc a) M →
      ∃ N, act M N a ∧ Words w N ∧ WritesIn M N (d+R.length) hi)
    (xs : List A) (hl : xs.map enc = vectors R) :
    ∃ N, Called w i d hi enc act M N R xs := by
  obtain ⟨P,built⟩ := execute hm ho hf sep hr
  obtain ⟨y,walk⟩ := built.trace
  obtain ⟨N,go,wn,hn,above⟩ := replay walk hcall xs hl built.words (Keep.refl _ _ _)
  have stop := finish (w := w) (M := N) (δ := d-i) (d := d) (e := d+R.length) (x := y)
  have rest := built.copied.written.held.frame (mem' := N) (fun z _ h => hn z (Nat.zero_le _) h)
  refine ⟨N,wn,?_,rest,_,_,built.copied,bounded built.words ho hf (.refl _),
    go,(Executes.of_runs (.single stop.1) (Executes.halt stop.2)).run_eq⟩
  intro z h
  rcases h with l|r
  · exact (hn z (Nat.zero_le _) (by omega)).trans (built.copied.written.away _ (.inl l))
  exact (above z (by omega) r).trans (built.copied.written.away _ (.inr (by omega)))

end DFVS.Flat.Mixed

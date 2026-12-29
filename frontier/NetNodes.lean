import Slots
import DFVS.RamNet

/-!
# The diagonal records of the split network

Inherited keys below q remain unchanged on original nodes. The
corresponding gates are offset by q. Two final names are reserved
for the terminals. One fixed program emits the node records from
the graph's diagonal records in the indexed order.
-/
namespace DFVS.Flat.NetNodes
open Cslib.WordRAM Cut.Net
open Induce (Mem Writes storePair words diag)
open Slots (Words WritesIn GraphAt)

variable {V : Type} {q : ℕ} {a : V → ℕ}

def key (q : ℕ) (a : V → ℕ) : Node V → ℕ
  | none => 2*q
  | some none => 2*q+1
  | some (some (.inl v)) => a v
  | some (some (.inr v)) => q+a v

@[simp] theorem key_orig (q : ℕ) (a : V → ℕ) (v : V) : key q a (orig v) = a v := rfl
@[simp] theorem key_gate (q : ℕ) (a : V → ℕ) (v : V) : key q a (gate v) = q+a v := rfl
@[simp] theorem key_source (q : ℕ) (a : V → ℕ) : key q a source = 2*q := rfl
@[simp] theorem key_sink (q : ℕ) (a : V → ℕ) : key q a sink = 2*q+1 := rfl

theorem names (hn : Keys.Names a q) : Keys.Names (key q a) (2*q+2) := by
  constructor
  · rintro (_|(_|u|u)) (_|(_|v|v)) h <;> simp only [key] at h
    all_goals try have hu := hn.lt u
    all_goals try have hv := hn.lt v
    all_goals first | rfl | omega | (have := hn.inj (show a u = a v by omega); subst v; rfl)
  rintro (_|(_|v|v)) <;> simp only [key] <;> first | omega | (have := hn.lt v; omega)

/-- Registers 0 through 2 hold one, two and q. Registers 3 and 4
delimit the unread vertex records. Register 5 is the output cursor,
and register 6 is the key currently being emitted. -/
def program : Program .standard 7 := [
  .branch (.eq 3 4) 13,
  .op (.load 6 3), .op (.bin .add 3 3 1),
  .op (.store 5 6), .op (.bin .add 5 5 0), .op (.store 5 6), .op (.bin .add 5 5 0),
  .op (.bin .add 6 2 6),
  .op (.store 5 6), .op (.bin .add 5 5 0), .op (.store 5 6), .op (.bin .add 5 5 0),
  .jump 0,
  .op (.bin .add 6 2 2),
  .op (.store 5 6), .op (.bin .add 5 5 0), .op (.store 5 6), .op (.bin .add 5 5 0),
  .op (.bin .add 6 6 0),
  .op (.store 5 6), .op (.bin .add 5 5 0), .op (.store 5 6), .op (.bin .add 5 5 0),
  .halt 5]

theorem fixed : program.length = 24 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def regs (M : Mem) (q i e j x : ℕ) : Data 7 := ⟨![1,2,q,i,e,j,x],M⟩

def pc (p : ℕ) (M : Mem) (q i e j x : ℕ) : State 7 :=
  ⟨p,regs M q i e j x⟩

variable {M N : Mem} {w p i e j b x u v : ℕ} {d : Indexed.Data V}

private theorem plus (r s t : Fin 7) (X Y : Data 7)
    (hp : program[p]? = some (.op (.bin .add r s t)))
    (he : X.regs s + X.regs t = v) (hw : Fits w v) (hy : X.set r v = Y) :
    Next w program ⟨p,X⟩ ⟨p+1,Y⟩ := by
  refine step_op (s := ⟨p,X⟩) hp ?_
  rw [Op.eval_bin,show BinOp.add.eval _ _ = X.regs s + X.regs t from rfl,
    he,Data.put_of_fits hw,hy]

private theorem pair (M : Mem) (j x : ℕ) : Writes M j [x,x] (storePair M j x x) := by
  constructor
  · rw [Block.holdsList_cons_iff,Block.holdsList_cons_iff]
    simp [storePair,Block.holdsList_nil]
  intro z hz
  change z < j ∨ j+2 ≤ z at hz
  rw [storePair,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

private theorem emit (p : ℕ) (M : Mem) (q i e j x : ℕ)
    (s₀ : program[p]? = some (.op (.store 5 6)))
    (s₁ : program[p+1]? = some (.op (.bin .add 5 5 0)))
    (s₂ : program[p+2]? = some (.op (.store 5 6)))
    (s₃ : program[p+3]? = some (.op (.bin .add 5 5 0)))
    (hw : Fits w (j+2)) :
    Runs w program (pc p M q i e j x) (pc (p+4) (storePair M j x x) q i e (j+2) x) 4 := by
  let T := Function.update M j x
  let U := storePair M j x x
  have h₀ : Next w program (pc p M q i e j x) (pc (p+1) T q i e j x) :=
    step_op (s := pc p M q i e j x) s₀ rfl
  have h₁ : Next w program (pc (p+1) T q i e j x) (pc (p+2) T q i e (j+1) x) := by
    refine plus 5 5 0 _ _ s₁ rfl (hw.of_le (show j+1 ≤ j+2 by omega)) ?_
    refine Data.ext ?_ rfl
    funext z; fin_cases z <;> rfl
  have h₂ : Next w program (pc (p+2) T q i e (j+1) x) (pc (p+3) U q i e (j+1) x) :=
    step_op (s := pc (p+2) T q i e (j+1) x) s₂ rfl
  have h₃ : Next w program (pc (p+3) U q i e (j+1) x) (pc (p+4) U q i e (j+2) x) := by
    refine plus 5 5 0 _ _ s₃ rfl hw ?_
    refine Data.ext ?_ rfl
    funext z; fin_cases z <;> rfl
  exact .head _ _ _ _ h₀ (.head _ _ _ _ h₁ (.head _ _ _ _ h₂ (.single h₃)))

private def four (M : Mem) (j u v : ℕ) := storePair (storePair M j u u) (j+2) v v

private theorem written (M : Mem) (j u v : ℕ) :
    Writes M j [u,u,v,v] (four M j u v) :=
  (pair M j u).append (pair _ _ v)

private theorem vertex (hi : i+2 ≤ e) (hw : Fits w (j+4))
    (he : e ≤ j) (hu : M i = u) (hq : q+u ≤ j) (x : ℕ) :
    Runs w program (pc 0 M q i e j x)
      (pc 0 (four M j u (q+u)) q (i+2) e (j+4) (q+u)) 13 := by
  have h₀ : Next w program (pc 0 M q i e j x) (pc 1 M q i e j x) := by
    unfold Next
    rw [step_branch (c := .eq 3 4) (t := 13) rfl,
      if_neg (show ¬(Cond.eq 3 4).Holds (pc 0 M q i e j x).data from show i ≠ e by omega)]
    rfl
  have h₁ : Next w program (pc 1 M q i e j x) (pc 2 M q i e j u) := by
    refine step_op (s := pc 1 M q i e j x) (o := .load 6 3) rfl ?_
    rw [Op.eval_load]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext z; fin_cases z <;> first | rfl | exact hu
  have h₂ : Next w program (pc 2 M q i e j u) (pc 3 M q (i+2) e j u) := by
    refine plus 3 3 1 _ _ rfl rfl (hw.of_le (show i+2 ≤ j+4 by omega)) ?_
    refine Data.ext ?_ rfl
    funext z; fin_cases z <;> rfl
  have h₃ := emit 3 M q (i+2) e j u rfl rfl rfl rfl (hw.of_le (by omega))
  let T := storePair M j u u
  have h₄ : Next w program (pc 7 T q (i+2) e (j+2) u) (pc 8 T q (i+2) e (j+2) (q+u)) := by
    refine plus 6 2 6 _ _ rfl rfl (hw.of_le (show q+u ≤ j+4 by omega)) ?_
    refine Data.ext ?_ rfl
    funext z; fin_cases z <;> rfl
  have h₅ := emit 8 T q (i+2) e (j+2) (q+u) rfl rfl rfl rfl hw
  have h₆ : Next w program (pc 12 (four M j u (q+u)) q (i+2) e (j+4) (q+u))
      (pc 0 (four M j u (q+u)) q (i+2) e (j+4) (q+u)) :=
    step_jump (s := pc 12 (four M j u (q+u)) q (i+2) e (j+4) (q+u)) (t := 0) rfl
  exact .head _ _ _ _ h₀ (.head _ _ _ _ h₁ (.head _ _ _ _ h₂
    (h₃.trans (.head _ _ _ _ h₄ (h₅.tail _ _ _ _ h₆)))))

private theorem terminals (hw : Fits w (j+4)) (hq : 2*q+1 ≤ j) (M : Mem) (i x : ℕ) :
    Runs w program (pc 0 M q i i j x)
      (pc 23 (four M j (2*q) (2*q+1)) q i i (j+4) (2*q+1)) 11 := by
  have h₀ : Next w program (pc 0 M q i i j x) (pc 13 M q i i j x) := by
    unfold Next
    rw [step_branch (c := .eq 3 4) (t := 13) rfl,if_pos (by rfl)]
    rfl
  have h₁ : Next w program (pc 13 M q i i j x) (pc 14 M q i i j (2*q)) := by
    refine plus 6 2 2 _ _ rfl (show q+q = 2*q by omega)
      (hw.of_le (show 2*q ≤ j+4 by omega)) ?_
    refine Data.ext ?_ rfl
    funext z; fin_cases z <;> rfl
  have h₂ := emit 14 M q i i j (2*q) rfl rfl rfl rfl (hw.of_le (by omega))
  let T := storePair M j (2*q) (2*q)
  have h₃ : Next w program (pc 18 T q i i (j+2) (2*q)) (pc 19 T q i i (j+2) (2*q+1)) := by
    refine plus 6 6 0 _ _ rfl rfl (hw.of_le (show 2*q+1 ≤ j+4 by omega)) ?_
    refine Data.ext ?_ rfl
    funext z; fin_cases z <;> rfl
  have h₄ := emit 19 T q i i (j+2) (2*q+1) rfl rfl rfl rfl hw
  exact .head _ _ _ _ h₀ (.head _ _ _ _ h₁ (h₂.trans (.head _ _ _ _ h₃ h₄)))

private def records (q : ℕ) (a : V → ℕ) (L : List V) :=
  words (key q a) (diag (L.foldr (fun v r => orig v :: gate v :: r) [source,sink]))

private theorem scan (hn : Keys.Names a q) (L : List V)
    (hr : Block.HoldsList i (words a (diag L)) M)
    (he : i+2*L.length = e) (lo : e ≤ j) (hs : 2*q+1 ≤ j)
    (hw : Fits w (j+4*L.length+4)) (x : ℕ) :
    ∃ N, Writes M j (records q a L) N ∧ Runs w program (pc 0 M q i e j x)
      (pc 23 N q e e (j+4*L.length+4) (2*q+1)) (13*L.length+11) := by
  induction L generalizing i j M x with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at he hw ⊢
    subst i
    exact ⟨_,written M j (2*q) (2*q+1),terminals hw hs M e x⟩
  | cons v L ih =>
    obtain ⟨hv,_,tail⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    rw [List.length_cons,Nat.mul_succ] at he hw
    have hh := hn.lt v
    have p := vertex (q := q) (by omega : i+2 ≤ e) (hw.of_le (show j+4 ≤ _ by omega))
      lo hv (by omega) x
    have hp := written M j (a v) (q+a v)
    have next : Block.HoldsList (i+2) (words a (diag L)) (four M j (a v) (q+a v)) := by
      apply tail.frame
      intro z _ h
      rw [Induce.length_words,List.length_map] at h
      exact hp.away _ (.inl (by omega))
    obtain ⟨N,bits,run⟩ := ih (j := j+4) next (by omega) (by omega) (by omega)
      (hw.of_le (by omega)) (q+a v)
    refine ⟨N,hp.append bits,?_⟩
    rw [List.length_cons,show j+4*(L.length+1)+4 = j+4+4*L.length+4 by omega,
      show 13*(L.length+1)+11 = 13+(13*L.length+11) by omega]
    exact p.trans run

def entry (M : Mem) (q b : ℕ) (d : Indexed.Data V) :=
  pc 0 M q (8*q) (8*q+2*d.vs.length) b 0

def finish (N : Mem) (q b : ℕ) (d : Indexed.Data V) :=
  let e := 8*q+2*d.vs.length
  pc 23 N q e e (b+4*d.vs.length+4) (2*q+1)

def cost (d : Indexed.Data V) := 13*d.vs.length+12

theorem cost_le (d : Indexed.Data V) : cost d ≤ 24*d.vol := by
  unfold cost Indexed.Data.vol
  omega

theorem length (d : Indexed.Data V) (q : ℕ) (a : V → ℕ) :
    (words (key q a) (diag d.nodes.val)).length = 4*d.vs.length+4 := by
  rw [Induce.length_words,diag,List.length_map,Indexed.Data.nodes_length]
  omega

structure Built (w q b : ℕ) (M N : Mem) (a : V → ℕ) (d : Indexed.Data V) : Prop where
  valid : d.Valid
  words : Words w N
  frame : WritesIn M N b (b+4*q)
  graph : GraphAt N a d (8*q)
  nodes : Block.HoldsList b (Induce.words (key q a) (diag d.nodes.val)) N
  written : Writes M b (Induce.words (key q a) (diag d.nodes.val)) N
  start : (entry M q b d).data.Bounded w
  trace : Runs w program (entry M q b d) (finish N q b d) (13*d.vs.length+11)

theorem Built.halt (h : Built w q b M N a d) :
    run w program (cost d) (entry M q b d) = some (b+4*d.vs.length+4,cost d) := by
  have stop : step w program (finish N q b d) = .halt (b+4*d.vs.length+4) :=
    step_halt (s := finish N q b d) (i := 5) rfl
  exact (Executes.of_runs h.trace (Executes.halt stop)).run_eq

theorem Built.bounded (h : Built w q b M N a d) {s : State 7} {t : ℕ}
    (hr : Runs w program (entry M q b d) s t) : s.data.Bounded w :=
  hr.bounded h.start

theorem execute (hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q)
    (hm : Words w M) (hg : GraphAt M a d (8*q)) (lo : 14*q ≤ b)
    (hw : Fits w (b+4*q)) :
    ∃ N, Built w q b M N a d := by
  unfold Indexed.Data.vol at hv
  have init : (entry M q b d).data.Bounded w := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hw.of_le <;> simp [entry,pc,regs] <;> omega
  obtain ⟨N,wr,go⟩ := scan hn d.vs hg.diagonal rfl
    (by omega : 8*q+2*d.vs.length ≤ b) (by omega) (hw.of_le (by omega)) 0
  have out : Writes M b (words (key q a) (diag d.nodes.val)) N := by
    rw [Indexed.Data.nodes,Indexed.Code.val_back]
    exact wr
  have frame : WritesIn M N b (b+4*q) := by
    intro z h
    apply out.away
    rw [length]
    omega
  refine ⟨N,hd,(go.bounded init).2,frame,?_,out.held,out,init,go⟩
  apply Block.HoldsList.frame hg
  intro z _ h
  rw [Induce.length_pack] at h
  exact frame z (.inl (by omega))

end DFVS.Flat.NetNodes

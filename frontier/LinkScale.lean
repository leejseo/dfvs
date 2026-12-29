import LinkInput

/-!
# Computing the offset exponent from actual input counts

The local width of a worker is a function of the original graph volume.
A four-register program computes it by repeated halving. The physical
machine has two more bits, so shifting a two by this result gives the
start of the control arena.
-/
namespace DFVS.Flat.LinkScale
open Cslib.WordRAM
open Link (Arg Layout)
open Induce (Mem)
open Slots (width)
open LinkInput (Ready pack)

variable {w u q n k : ℕ} {es xs : List (Fin n × Fin n)} {y : Data 48} {M : Mem}

def program : Program .standard 4 := [
  .branch (.eq 2 0) 4, .op (.bin .div 2 2 1), .op (.bin .add 3 3 1), .jump 0, .halt 3]

theorem fixed : Link.Fixed program := by
  simp [program,Link.Fixed, Program.IsRandFree, Instr.IsRandFree, Program.ReadsWidth,
    Instr.ReadsWidth,Op.ReadsWidth,Op.bin]

def bank (M : Mem) (q u : ℕ) : Data 4 := ⟨![1,2,q,u],M⟩

theorem round (h : 2 ≤ q) (hq : Fits w q) (hu : Fits w (u+2)) :
    Runs w program ⟨0,bank M q u⟩ ⟨0,bank M (q/2) (u+2)⟩ 4 := by
  have a : Next w program ⟨0,bank M q u⟩ ⟨1,bank M q u⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 0) (t := 4) rfl, if_neg (show ¬(Cond.eq 2 0).Holds (bank M q u) from (show q ≠ 1 by omega))]
  have b : Next w program ⟨1,bank M q u⟩ ⟨2,bank M (q/2) u⟩ := by
    apply step_op (s := ⟨1,bank M q u⟩) (o := .bin .div 2 2 1) rfl
    change Data.put w (bank M q u) 2 (q/2) = _
    rw [Data.put_of_fits (hq.of_le (Nat.div_le_self _ _))]
    congr 1
    exact Data.ext (by funext j; fin_cases j <;> rfl) rfl
  have c : Next w program ⟨2,bank M (q/2) u⟩ ⟨3,bank M (q/2) (u+2)⟩ := by
    apply step_op (s := ⟨2,bank M (q/2) u⟩) (o := .bin .add 3 3 1) rfl
    change Data.put w (bank M (q/2) u) 3 (u+2) = _
    rw [Data.put_of_fits hu]
    congr 1
    exact Data.ext (by funext j; fin_cases j <;> rfl) rfl
  have d : Next w program ⟨3,bank M (q/2) (u+2)⟩ ⟨0,bank M (q/2) (u+2)⟩ :=
    step_jump (s := ⟨3,bank M (q/2) (u+2)⟩) rfl
  exact .tail _ _ _ _ (.tail _ _ _ _ (.tail _ _ _ _ (.tail _ _ _ _ (.refl _) a) b) c) d

theorem loop (hp : 0 < q) (hq : Fits w q) (hu : Fits w (u+2*q.log2)) :
    Runs w program ⟨0,bank M q u⟩ ⟨4,bank M 1 (u+2*q.log2)⟩ (4*q.log2+1) := by
  induction q using Nat.strong_induction_on generalizing u with
  | h q ih =>
    by_cases h : 2 ≤ q
    · have log : q.log2 = (q/2).log2 + 1 := by rw [Nat.log2_def q,if_pos h]
      have eq : u+2*q.log2 = u+2+2*(q/2).log2 := by omega
      rw [eq] at hu ⊢
      rw [show 4*q.log2+1 = 4+(4*(q/2).log2+1) by omega]
      exact (round h hq (hu.of_le (by omega))).trans
        (ih (q/2) (by omega) (by omega) (hq.of_le (by omega)) hu)
    have : q = 1 := by omega
    subst q
    refine .tail _ _ _ _ (.refl _) ?_
    unfold Next
    rw [step_branch (c := .eq 2 0) (t := 4) rfl, if_pos (by rfl)]
    rfl

def args : List (Arg 48) := [
  .const 0 1, .const 1 2, .copy 2 19, .const 3 8, .const 4 0]

def call := Link.call (Layout.low (by decide : 4+2 ≤ 48)) args program 0 24

def prepare := pack.seq call

theorem good : prepare.Good := LinkInput.good.seq (Link.call_good _ _ fixed _ _)

theorem size : prepare.size = 241 := rfl

def time (n m l : ℕ) := LinkInput.time n m l + (8*(n+m+1).log2+11)

theorem compute (h : Ready es k xs y) :
    ∃ z, call.RunsTo (width (n+es.length+1)) y z (8*(n+es.length+1).log2+11) ∧
      Ready es k xs z ∧ z.regs 24 = width (n+es.length+1) := by
  let q := n+es.length+1
  let w := width q
  let x := bank y.mem q 8
  have hi := Dedup.room n es.length
  have ok : Arg.Safe w y args := by
    simp [Arg.Safe,Arg.safe,Arg.value,args]
    all_goals repeat' first | constructor | exact hi.of_le (by omega)
  have hx : x.Bounded w := by
    refine ⟨?_,h.bounded.2⟩
    intro r
    fin_cases r <;> apply hi.of_le <;> simp [x,bank,q] <;> omega
  have reg (j : Fin 4) :
      (Arg.eval y args).regs ((Layout.low (by decide : 4+2 ≤ 48)).reg j) = x.regs j := by
    fin_cases j <;> simp [x,bank,Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,args,
      Function.update,h.header.volume,q]
  have base : (Arg.eval y args).regs (Layout.low (by decide : 4+2 ≤ 48)).base = 0 := rfl
  have go := loop (M := y.mem) (w := w) (u := 8) (q := q) (Nat.succ_pos _)
    (hi.of_le (by unfold q; omega)) ((fits_self w).of_le (by unfold w width; omega))
  rw [show 8+2*q.log2 = w by unfold w width; omega] at go
  have stop : step w program ⟨4,bank y.mem 1 w⟩ = .halt w :=
    step_halt (s := ⟨4,bank y.mem 1 w⟩) (i := 3) rfl
  obtain ⟨z,steps,val,mem,away⟩ := Link.native (limit := 15) (by decide : 4+2 ≤ 48)
    (by decide) (by simp [args,Arg.dest]) fixed.2 ok hx reg base rfl go stop 24
  rw [show Link.ticks args (4*q.log2+1+1) = 8*q.log2+11 by
    rw [Link.ticks,show args.length = 5 from rfl]; omega] at steps
  have run := steps (Link.At.whole (call.code 0))
  refine ⟨z,steps,⟨h.nodup,h.eq,h.length,h.header.frame (by decide) away,?_,?_,?_,
    run.bounded h.bounded⟩,val⟩
  · exact (away 22 (by decide) (by decide)).trans h.endpos
  · exact (away 23 (by decide) (by decide)).trans h.arcpos
  rw [mem]
  exact h.graph

theorem execute (es : List (Fin n × Fin n)) (k : ℕ) :
    ∃ xs y, prepare.RunsTo (width (n+es.length+1)) (LinkInput.start es k) y
        (time n es.length xs.length) ∧
      Ready es k xs y ∧ y.regs 24 = width (n+es.length+1) := by
  obtain ⟨xs,y,r,h⟩ := LinkInput.execute es k
  obtain ⟨z,s,hz,f⟩ := compute h
  exact ⟨xs,z,r.seq s,hz,f⟩

theorem time_le {m l : ℕ} (h : l ≤ m) : time n m l ≤ 91*(n+m+1) := by
  have := Nat.log2_le_self (n+m+1)
  unfold time LinkInput.time
  omega

end DFVS.Flat.LinkScale

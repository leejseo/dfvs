import GateResult

/-!
# The terminal guard, including the copy of the terminal mask

Use the real terminal bank at 23q. The guard forms D+s only in
the success case, even when the two input words have a large sum.
-/
namespace DFVS.Flat.GateGuard
open Cslib.WordRAM
open Induce (Mem)
open Slots (BankAt width)
open Indexed (Mask diff)
open MaskLoad (Setup)

def program : Program .standard 13 := [
  .branch (.eq 3 4) 8, .op (.load 11 3), .op (.bin .add 12 11 5), .op (.load 12 12),
  .op (.store 11 12), .op (.bin .add 10 10 12), .op (.bin .add 3 3 2), .jump 0,
  .branch (.lt 6 10) 15, .op (.bin .add 12 6 7), .branch (.lt 12 8) 15,
  .op (.bin .sub 12 12 8), .branch (.lt 12 9) 15, .op (.bin .add 12 8 9),
  .halt 1, .halt 0]

theorem fixed : program.length = 16 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Config where
  q : ℕ
  e : ℕ
  h : ℕ
  b : ℕ
  D : ℕ
  s : ℕ

structure Bank where
  mem : Mem
  i : ℕ
  c : ℕ
  k : ℕ
  u : ℕ

def Bank.data (x : Bank) (a : Config) : Data 13 :=
  ⟨![0,1,2,x.i,a.e,23*a.q,a.h,a.b,a.D,a.s,x.c,x.k,x.u],x.mem⟩

def pc (a : Config) (i : ℕ) (x : Bank) : State 13 := ⟨i,x.data a⟩

abbrev Run (w : ℕ) (a : Config) (i : ℕ) (x : Bank) (k : ℕ) (y : Bank) (t : ℕ) :=
  Runs w program (pc a i x) (pc a k y) t

variable {w p r t : ℕ} {a : Config} {x y : Bank}

def Bank.put (x : Bank) (j : Fin 13) (n : ℕ) :=
  match j.val with
  | 3 => {x with i := n}
  | 10 => {x with c := n}
  | 11 => {x with k := n}
  | 12 => {x with u := n}
  | _ => x

private theorem update (i : Fin 13) (n : ℕ) (hi : i.val = 3 ∨ 10 ≤ i.val) :
    (x.data a).set i n = (x.put i n).data a := by
  refine Data.ext ?_ (by fin_cases i <;> rfl)
  funext j
  fin_cases i <;> first | (exfalso; exact (by decide : ¬ _) hi) | (fin_cases j <;> rfl)

private theorem load (i j : Fin 13) (z : ℕ)
    (hp : program[p]? = some (.op (.load i j))) (hi : i.val = 3 ∨ 10 ≤ i.val)
    (hz : x.mem ((x.data a).regs j) = z)
    (go : Run w a (p+1) (x.put i z) r y t) : Run w a p x r y (t+1) := by
  refine go.head _ _ _ _ (step_op (s := pc a p x) hp ?_)
  change Op.eval _ _ (x.data a) = _
  rw [Op.eval_load,update i _ hi,← hz]
  rfl

private theorem alu (o : BinOp) (i j k : Fin 13) (z : ℕ)
    (hp : program[p]? = some (.op (.bin o i j k))) (hi : i.val = 3 ∨ 10 ≤ i.val)
    (hz : o.eval ((x.data a).regs j) ((x.data a).regs k) = z) (hf : Fits w z)
    (go : Run w a (p+1) (x.put i z) r y t) : Run w a p x r y (t+1) := by
  refine go.head _ _ _ _ (step_op (s := pc a p x) hp ?_)
  change Op.eval _ _ (x.data a) = _
  rw [Op.eval_bin,hz,Data.put_of_fits hf,update i _ hi]

private theorem save (go : Run w a 5 {x with mem := Function.update x.mem x.k x.u} r y t) :
    Run w a 4 x r y (t+1) :=
  go.head _ _ _ _ (step_op (s := pc a 4 x) (o := .store 11 12) rfl rfl)

private theorem yes (c : Cond 13) (i : ℕ) (hp : program[p]? = some (.branch c i))
    (h : c.Holds (x.data a)) (go : Run w a i x r y t) : Run w a p x r y (t+1) := by
  refine go.head _ _ _ _ ?_
  unfold Next pc
  rw [step_branch hp,if_pos h]

private theorem no (c : Cond 13) (i : ℕ) (hp : program[p]? = some (.branch c i))
    (h : ¬c.Holds (x.data a)) (go : Run w a (p+1) x r y t) : Run w a p x r y (t+1) := by
  refine go.head _ _ _ _ ?_
  unfold Next pc
  rw [step_branch hp,if_neg h]

def next (x : Bank) (k : ℕ) (z : Bool) : Bank :=
  ⟨Function.update x.mem k z.toNat,x.i+2,x.c+z.toNat,k,z.toNat⟩

theorem tick (k : ℕ) (z : Bool) (hi : x.i+2 ≤ a.e) (he : Fits w a.e) (hw : Fits w (24*a.q))
    (hu : k < a.q) (hc : x.c+z.toNat ≤ a.q) (hk : x.mem x.i = k)
    (hz : x.mem (k+23*a.q) = z.toNat) : Run w a 0 x 0 (next x k z) 8 := by
  refine no (.eq 3 4) 8 rfl (show x.i ≠ a.e by omega) ?_
  refine load 11 3 k rfl (by decide) hk ?_
  refine alu .add 12 11 5 (k+23*a.q) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 12 12 z.toNat rfl (by decide) hz ?_
  refine save ?_
  refine alu .add 10 10 12 (x.c+z.toNat) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine alu .add 3 3 2 (x.i+2) rfl (by decide) rfl (he.of_le hi) ?_
  exact .single (step_jump (s := pc a 7 (next x k z)) (t := 0) rfl)

variable {V : Type} {key : V → ℕ} {T : Mask V} {M N : Mem}

theorem scan (hn : Keys.Names key a.q) (he : Fits w a.e) (hw : Fits w (24*a.q))
    (L : List V) (lo : a.q ≤ x.i) (hi : x.i+2*L.length = a.e)
    (hc : x.c+L.length ≤ a.q) (hr : Block.HoldsList x.i (Induce.words key (Induce.diag L)) x.mem)
    (ht : BankAt x.mem key T (23*a.q)) (hout : BankAt N key T 0)
    (fr : ∀ z, (∀ v ∈ L, z ≠ key v) → N z = x.mem z) :
    ∃ y, Run w a 0 x 8 y (8*L.length+1) ∧ y.mem = N ∧ y.c = x.c+(L.filter T).length := by
  induction L generalizing x with
  | nil =>
    have eq : x.i = a.e := by simpa using hi
    exact ⟨x,yes (.eq 3 4) 8 rfl eq (.refl _),
      funext (fun z => (fr z (by simp)).symm),rfl⟩
  | cons v L ih =>
    rw [List.length_cons,Nat.mul_succ] at hi
    rw [List.length_cons] at hc
    obtain ⟨k,_,tail⟩ := (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have hk := hn.lt v
    have h := Bool.toNat_le (T v)
    let y := next x (key v) (T v)
    have step := tick (key v) (T v) (by omega) he hw hk (by omega) k (ht v)
    have st : BankAt y.mem key T (23*a.q) := fun u =>
      (Function.update_of_ne (by omega : key u+23*a.q ≠ key v) _ _).trans (ht u)
    have ht' := tail.frame (mem' := y.mem) fun z l _ => Function.update_of_ne (by omega) _ _
    obtain ⟨z,g,me,ct⟩ := ih (x := y) (by simp only [y,next]; omega) (by simp only [y,next]; omega)
      (by simp only [y,next]; omega) ht' st (by
        intro r neq
        by_cases e : r = key v
        · subst r; simp only [y,next,Function.update_self]; exact hout v
        simp only [y,next,Function.update_of_ne e]
        exact fr _ (by simpa [e]))
    refine ⟨z,?_,me,?_⟩
    · rw [List.length_cons,show 8*(L.length+1)+1 = 8+(8*L.length+1) by omega]
      exact step.trans g
    · have len : ((v::L).filter T).length = (L.filter T).length+(T v).toNat := by
        cases h : T v <;> simp [h]
      simp only [y,next] at ct
      rw [len]; omega

def accept (a : Config) (c : ℕ) : Bool := decide (c ≤ a.h ∧ a.D+a.s ≤ a.h+a.b)

theorem finish (hw : Fits w (a.h+a.b)) (x : Bank) :
    ∃ y i t, Run w a 8 x i y t ∧ y.mem = x.mem ∧ y.c = x.c ∧
      (accept a x.c = true → y.u = a.D+a.s) ∧
      step w program (pc a i y) = .halt (accept a x.c).toNat ∧ t ≤ 6 := by
  by_cases h : a.h < x.c
  · have eq : accept a x.c = false := by simp only [accept,decide_eq_false_iff_not]; omega
    rw [eq]
    exact ⟨x,15,1,yes (.lt 6 10) 15 rfl h (.refl _),rfl,rfl,by simp,step_halt (i := 0) rfl,by omega⟩
  let y := {x with u := a.h+a.b}
  have add : Run w a 8 x 10 y 2 :=
    no (.lt 6 10) 15 rfl h (alu .add 12 6 7 _ rfl (by decide) rfl hw (.refl _))
  by_cases e : a.h+a.b < a.D
  · have eq : accept a x.c = false := by simp only [accept,decide_eq_false_iff_not]; omega
    rw [eq]
    exact ⟨y,15,_,add.trans (yes (.lt 12 8) 15 rfl e (.refl _)),rfl,rfl,
      by simp,step_halt (i := 0) rfl,by omega⟩
  let z := {x with u := a.h+a.b-a.D}
  have sub : Run w a 10 y 12 z 2 := no (.lt 12 8) 15 rfl e
    (alu .sub 12 12 8 (a.h+a.b-a.D) rfl (by decide) rfl (hw.of_le (by omega)) (.refl _))
  by_cases f : a.h+a.b-a.D < a.s
  · have eq : accept a x.c = false := by simp only [accept,decide_eq_false_iff_not]; omega
    rw [eq]
    exact ⟨z,15,_,(add.trans sub).trans (yes (.lt 12 9) 15 rfl f (.refl _)),rfl,rfl,
      by simp,step_halt (i := 0) rfl,by omega⟩
  have eq : accept a x.c = true := by simp only [accept,decide_eq_true_eq]; omega
  rw [eq]
  let r := {x with u := a.D+a.s}
  have ok : Run w a 12 z 14 r 2 := no (.lt 12 9) 15 rfl f
    (alu .add 12 8 9 (a.D+a.s) rfl (by decide) rfl (hw.of_le (by omega)) (.refl _))
  exact ⟨r,14,_,(add.trans sub).trans ok,rfl,rfl,fun _ => rfl,step_halt (i := 1) rfl,by omega⟩


variable {q h b D s j : ℕ} {d : Indexed.Data V} {W C L : Mask V}

def config (q : ℕ) (d : Indexed.Data V) (h b D s : ℕ) : Config :=
  ⟨q,8*q+2*d.vs.length,h,b,D,s⟩

def entry (M : Mem) (q : ℕ) : Bank := ⟨M,8*q,0,0,0⟩

def cost (d : Indexed.Data V) := 8*d.vs.length+8

structure Decided (w q : ℕ) (M N : Mem) (d : Indexed.Data V) (T : Mask V)
    (h b D s : ℕ) : Prop where
  start : ((entry M q).data (config q d h b D s)).Bounded w
  trace : let a := config q d h b D s
    let ok := decide ((d.card T).val ≤ h ∧ D+s ≤ h+b)
    ∃ y i t, Run w a 0 (entry M q) i y t ∧ y.mem = N ∧ y.c = (d.card T).val ∧
      (ok = true → y.u = D+s) ∧ step w program (pc a i y) = .halt ok.toNat ∧ t+1 ≤ cost d

theorem execute (k : Setup q M key d) (hh : h ≤ q) (hb : b ≤ q)
    (hw : width q ≤ w) (hD : Fits w D) (hs : Fits w s)
    (ht : BankAt M key T (23*q)) (copy : CutLoad.Copy q M N key d T (23*q) 0) :
    Decided w q M N d T h b D s := by
  let a := config q d h b D s
  have := k.hq
  have := CutLoad.big k.hq
  have hf := (k.hw.mono hw).of_le (show 24*q ≤ Pivot.base q+q by omega)
  have hv := k.hv
  unfold Indexed.Data.vol at hv
  have he : Fits w a.e := hf.of_le (by simp only [a,config]; omega)
  obtain ⟨y,trace,mem,cnt⟩ := scan (a := a) (x := entry M q) k.hn he hf d.vs
    (by simp only [entry,a,config]; omega) rfl (by simp only [entry,a,config]; omega)
    k.hg.diagonal ht copy.written (fun i neq => copy.untouched i (fun v => neq v (k.hd.verts.all v)))
  have eq : y.c = (d.card T).val := by simpa [entry,Indexed.Data.val_card] using cnt
  obtain ⟨z,i,t,last,m,c,hit,stop,le⟩ :=
    finish (a := a) (hf.of_le (by simp only [a,config]; omega)) y
  rw [eq] at hit stop
  refine ⟨⟨?_,fun i => (k.hm i).mono hw⟩,z,i,_,trace.trans last,m.trans mem,c.trans eq,hit,stop,
    by unfold cost; omega⟩
  intro r
  fin_cases r <;> first | exact hD | exact hs | (apply hf.of_le; simp [entry,Bank.data,config] <;> omega)

theorem Decided.halt (f : Decided w q M N d T h b D s) :
    ∃ t ≤ cost d, run w program (cost d) (pc (config q d h b D s) 0 (entry M q)) =
      some ((decide ((d.card T).val ≤ h ∧ D+s ≤ h+b)).toNat,t) := by
  obtain ⟨y,i,t,go,_,_,_,stop,le⟩ := f.trace
  exact ⟨_,le,run_mono (Executes.of_runs go (Executes.halt stop)).run_eq le⟩

theorem cost_le (d : Indexed.Data V) (T : Mask V) :
    cost d ≤ (GateWitness.countMeter d T).ram + 3*d.vs.length + 3 := by
  simp only [cost,GateWitness.countMeter,Publish.cost,CheckMask.cost]
  omega

variable [Fintype V] [DecidableEq V]

theorem guard (k : Setup q M key d) (i : GateResident.Inputs q M key W C L T)
    (hh : h ≤ q) (hb : b ≤ q) (hw : width q ≤ w) (hD : Fits w D) (hs : Fits w s)
    (f : GateResident.Computed q M N key d W C L T h b D s j) :
    ∃ P, Decided w q M P d T h b D s ∧
      (if (d.card T).val ≤ h ∧ D+s ≤ h+b then
        let r := (d.isolate C).val
        ∃ X Y, CutLoad.Archive q P X key d C ∧
          GateResident.Selected q X Y key r W C L T (D+s) s j ∧ CutStage.Closed q Y N key d
      else Pool.Finish q P N key d none) := by
  obtain ⟨P,t,_,u⟩ := f.trace
  exact ⟨P,execute k hh hb hw hD hs i.t t,u⟩

theorem charge_le (hd : d.Valid) (W C L T : Mask V) (h b D s j : ℕ) :
    GatePool.charge d W C L T h b D s j + 3 ≤ 30*(d.traceChoice W C L T h b D s j).time := by
  have pay : CutPath.Paid (GatePool.meter d W C L T h b D s j)
      (d.traceChoice W C L T h b D s j).time 3 := by
    have iso := CutStage.paid d C
    rw [GatePool.meter,Indexed.Data.traceChoice,Indexed.Code.time_bind]
    split
    · rw [Indexed.Code.time_bind]
      obtain ⟨sq,sl,sr⟩ := GateFilter.paid (hd.isolate C) W (diff L C) T (D+s) s j
      have bill := GateMachine.cost_le (d.isolate C).val W (diff L C) T (D+s) s j
      constructor <;> simp only [CutPath.Meter.add,GateWitness.countMeter,Indexed.Data.time_card,
        Publish.cost,CheckMask.cost] <;> omega
    · constructor <;> simp only [CutPath.Meter.add,Pool.finishMeter,GateWitness.countMeter,
        Indexed.Data.time_card,Publish.cost,SccReset.cost,CheckMask.cost] <;> omega
  exact pay.charge

end DFVS.Flat.GateGuard

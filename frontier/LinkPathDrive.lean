import LinkPathEntry
import LinkPathFee

/-! # The linked path controller -/
namespace DFVS.Flat.LinkPath
open Cslib.WordRAM
open Link (Segment At loc)
open LinkPorts (Placed)
open CutControl (Bank config mode program Trace)
open Slots (width Words)
open Indexed (Mask)
open Induce (Mem)

def path (g : Bool) :=
  LinkPorts.drive layout program (worker (query (mode g))) (worker (query .child))
    (worker inspect) 1 1 5

theorem path_good (g : Bool) : (path g).Good :=
  LinkPorts.good CutControl.fixed.2 (worker_good (query_good _))
    (worker_good (query_good _)) (worker_good inspect_good) 1 1 5

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W S T U I D A : Mask V}
  {y z : Data 66} {q p w u t i j k pc : ℕ} {a b : Bank} {g : Bool}
  {Q : Program .standard 66} {N : Mem}

abbrev PlacedAt (Q : Program .standard 66) (pc : ℕ) (g : Bool) :=
  Placed Q pc layout program (worker (query (mode g))) (worker (query .child))
    (worker inspect) 1 1 5

theorem port (h : PlacedAt Q pc g) {r : CutLoad.Mode}
    (hc : r = .cut → g = false) (hg : r = .gate → g = true) :
    LinkPorts.Reach Q (loc pc (CutControl.port r)) (loc pc 1) (worker (query r)) := by
  cases r with
  | child => exact h.two
  | cut => rw [hc rfl] at h; exact h.one
  | gate => rw [hg rfl] at h; exact h.one

theorem unchanged {s t : State 12} (go : Runs w program s t i) : t.data.mem = s.data.mem := by
  induction go with
  | refl => rfl
  | tail t u _ h stepGo ih =>
    apply Eq.trans _ ih
    unfold Next at stepGo
    cases hpc : program[t.pc]? with
    | none => simp [step,hpc] at stepGo
    | some ins =>
      cases ins with
      | op o =>
        cases he : o.eval w t.data with
        | none => rw [step_op_fault hpc he] at stepGo; cases stepGo
        | some x =>
          rw [step_op hpc he] at stepGo
          cases stepGo
          change x.mem = _
          cases o with
          | const d v =>
            obtain ⟨_,rfl⟩ := Data.put_eq_some.mp he
            rfl
          | alu f d args =>
            obtain ⟨_,_,_,rfl⟩ := Op.eval_alu_eq_some.mp he
            rfl
          | load | copy => cases he; rfl
          | store d j =>
            have hx := List.mem_of_getElem? hpc
            simp [program,Op.bin] at hx
      | jump j => rw [step_jump hpc] at stepGo; cases stepGo; rfl
      | branch c j => rw [step_branch hpc] at stepGo; cases stepGo; rfl
      | halt j => rw [step_halt hpc] at stepGo; cases stepGo
      | rand d a => rw [step_rand hpc] at stepGo; cases stepGo

theorem resume (h : PlacedAt Q pc g) (s : Ready y (config d q p g) a)
    (hy : y.Bounded w) (hu : u ≤ w)
    (go : CutControl.Run u (config d q p g) i a j b t) :
    ∃ z, Runs w Q ⟨loc pc i,y⟩ ⟨loc pc j,z⟩ (2*t) ∧ Ready z (config d q p g) b := by
  obtain ⟨z,run,m,fr⟩ := LinkPorts.move h.header CutControl.fixed.2.2 hu s.state hy go
  have keep (r : Fin 66) (hr : 64 ≤ r.val) : z.regs r = y.regs r := by
    apply fr.regs
    · change r ≠ 63; omega
    · intro i e
      have : r.val = 50+i.val := congrArg Fin.val e
      omega
  exact ⟨z,run,m,(keep 64 (by decide)).trans s.exponent,(keep 65 (by decide)).trans s.ctrl⟩

variable [Fintype V] [DecidableEq V]

set_option maxHeartbeats 850000 in
theorem replay (h : PlacedAt Q pc g) (hd : d.Valid) (hv : d.vol ≤ q) (hp : p ≤ 2*q)
    (hw : width q ≤ w) (hu : u ≤ w) (hy : y.Bounded w)
    (s : Ready y (config d q p g) a) (hm : Words (width q) a.mem)
    (go : Trace u (config d q p g) key d W S T U i a j b t) :
    ∃ z n, Runs w Q ⟨loc pc i,y⟩ ⟨loc pc j,z⟩ n ∧
      Ready z (config d q p g) b ∧ Words (width q) b.mem ∧ n ≤ 20*t := by
  induction go generalizing y with
  | run r =>
    obtain ⟨z,run,rdy⟩ := resume h s hy hu r
    exact ⟨z,_,run,rdy,Eq.mpr (congrArg (Words (width q)) (unchanged r)) hm,by omega⟩
  | @query x N I D r hc hg e =>
    obtain ⟨ok,loc⟩ := s.init hv hw
    have real : CutLoad.Query q (load y).mem N key d W S T U p I D r := by
      rw [s.mem]; exact e
    obtain ⟨z,t,run,le,mem,flag⟩ := query_run loc hp (by rw [s.mem]; exact hm) real
    obtain ⟨u,use,endp⟩ := work s hw hy ok (query_good r) run
    rw [mem,flag] at endp
    have f := query_paid hd W S T U p I D r
    exact ⟨u,_,port h hc hg use,endp,real.output.hm,by rw [show args.length = 18 from rfl]; simp only [config]; omega⟩
  | @inspect x N A D e m =>
    obtain ⟨ok,loc⟩ := s.init hv hw
    rw [e] at loc
    have real : CutPath.Inspected q (load y).mem N key d A D x.j := by rw [s.mem]; exact m
    obtain ⟨z,t,run,le,mem,flag⟩ := inspect_run loc hv (by rw [s.mem]; exact hm) real
    obtain ⟨u,use,endp⟩ := work s hw hy ok inspect_good run
    rw [mem,flag] at endp
    have f := inspect_paid d A D
    exact ⟨u,_,h.three use,endp,real.words,by rw [show args.length = 18 from rfl]; omega⟩
  | seq _ _ left right =>
    obtain ⟨v,_,f,rdy,words,le⟩ := left hy s hm
    obtain ⟨z,_,e,done,out,l⟩ := right (f.bounded hy) rdy words
    exact ⟨z,_,f.trans e,done,out,by omega⟩

end DFVS.Flat.LinkPath

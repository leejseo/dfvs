import LinkExit

/-! # Selecting the surviving banks by the physical side and retention words -/
namespace DFVS.Flat.LinkExit
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (BankAt width)
open Pivot (base)
open LinkBanks (StateAt Loc)
open LinkPlace (send Source)
open Indexed (Mask zero Division)
open LinkIf (branch)
open LinkDivision (code)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {A B S R Y : Mask V}
  {q k j n m : ℕ} {x y z : Data 48} {p : Division V}

theorem choose_run (s : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hm : m ≤ 22) (hl : n ≤ 22)
    (hs : BankAt y.mem key S (base q+16*q)) (ha : Source y key A q m)
    (hb : Source y key B q n) :
    ∃ z t, (choose m n).RunsTo (width q) y z t ∧ t ≤ 78*d.vs.length+105 ∧
      Result y z d key q k ⟨S,A,if y.regs 8 = 0 then zero else B,y.regs 7⟩ := by
  have ok : Arg.Safe (width q) y takeArgs := by simp [Arg.Safe,Arg.safe,Arg.value,takeArgs]
  have save := Segment.assign ok
  let u := Arg.eval y takeArgs
  have out : StateAt u d key q k j :=
    ⟨⟨s.budget,s.volume,s.diag,s.size,s.endpos,s.arcpos,s.exponent,s.ctrl,s.base,s.wire,s.rounds⟩,
      s.words,s.graph⟩
  have budget : (u.set 0 0).regs 40 = y.regs 7 := rfl
  have done : (u.set 0 0).regs 42 = 0 := rfl
  have sa : Source (u.set 0 0) key A q m := ha
  by_cases keep : y.regs 8 = 0
  · rw [if_pos keep]
    obtain ⟨z,t,go,le,h⟩ := LinkPlace.execute (set0 out 0) hd hn hv hm
      (by decide : 0 ≤ 22) hs sa (B := zero) (by rfl)
    have yes := LinkIf.yes (by decide : (8 : Fin 48) ≠ 0) (fits_zero _)
      (show u.regs 8 = 0 from keep) (send m n) go
    exact ⟨z,_,save.seq yes,by rw [show takeArgs.length = 2 from rfl]; omega,
      ⟨j,h.out⟩,h.sep,h.left,h.right,h.keep.sub (by omega) (by omega),
      fun i l => h.high i (by omega),(h.same 40 (by decide)).trans budget,
      (h.same 42 (by decide)).trans done⟩
  rw [if_neg keep]
  have sb : Source (u.set 0 0) key B q n := hb
  obtain ⟨z,t,go,le,h⟩ := LinkPlace.execute (set0 out 0) hd hn hv hm hl hs sa sb
  have no := LinkIf.no (by decide : (8 : Fin 48) ≠ 0) (fits_zero _)
    (show u.regs 8 ≠ 0 from keep) (send m 0) go
  exact ⟨z,_,save.seq no,by rw [show takeArgs.length = 2 from rfl]; omega,
    ⟨j,h.out⟩,h.sep,h.left,h.right,h.keep.sub (by omega) (by omega),
    fun i l => h.high i (by omega),(h.same 40 (by decide)).trans budget,
    (h.same 42 (by decide)).trans done⟩

variable [Fintype V] [DecidableEq V]

theorem side (h : LinkDivision.Computed x y d key q k j S B R Y) :
    ((d.regions k S B R Y).val.1 = none ↔ y.regs 25 = 0) ∧
    (d.regions k S B R Y).val.2.1 = (Regions.masks d S B R Y).nextS ∧
    (d.regions k S B R Y).val.2.2 = (Regions.masks d S B R Y).nextB := by
  rw [← h.read]
  by_cases l : y.regs 25 = 0 <;> simp [Regions.decode,code,l]

theorem selected (h : LinkDivision.Computed x y d key q k j S B R Y)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hp : (d.regions k S B R Y).val.1 = some p) :
    ∃ z t, select.RunsTo (width q) (y.set 0 0) z t ∧ t ≤ 78*d.vs.length+108 ∧
      Result y z d key q k p := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have one : Fits (width q) 1 := (Pivot.room hq).of_le (by omega)
  have u := set0 (set0 h.out 0) 1
  have nz : y.regs 25 ≠ 0 := fun g => by rw [(side h).1.mpr g] at hp; contradiction
  rw [← h.read] at hp
  unfold Regions.decode code at hp
  by_cases l : y.regs 25 = 1
  · obtain ⟨z,t,go,le,out⟩ := choose_run u hd hn hv (by decide : 18 ≤ 22)
      (by decide : 20 ≤ 22) h.sep (A := (Regions.masks d S B R Y).left)
      (B := (Regions.masks d S B R Y).restL) h.left h.restL
    have enter := LinkIf.yes (by decide : (25 : Fin 48) ≠ 0) one
      (show (y.set 0 0).regs 25 = 1 from l) (choose 19 21) go
    simp only [if_neg nz,if_pos l,Option.some.injEq] at hp
    subst p
    exact ⟨z,_,enter,by omega,out.before (fun _ _ _ => rfl) (fun _ _ => rfl)⟩
  obtain ⟨z,t,go,le,out⟩ := choose_run u hd hn hv (by decide : 19 ≤ 22)
    (by decide : 21 ≤ 22) h.sep (A := (Regions.masks d S B R Y).right)
    (B := (Regions.masks d S B R Y).restR) h.right h.restR
  have enter := LinkIf.no (by decide : (25 : Fin 48) ≠ 0) one
    (show (y.set 0 0).regs 25 ≠ 1 from l) (choose 18 20) go
  simp only [if_neg nz,if_neg l,Option.some.injEq] at hp
  subst p
  exact ⟨z,_,enter,by omega,out.before (fun _ _ _ => rfl) (fun _ _ => rfl)⟩

end DFVS.Flat.LinkExit

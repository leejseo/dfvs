import TicketAddress
import TicketSeekRun

/-! # Address of the split rank, followed by its labels, from live RAM words -/
namespace DFVS.Flat.TicketQuery
open Cslib.WordRAM
open Link (Arg Layout)
open TicketPatch (R)
set_option maxRecDepth 3000
set_option maxHeartbeats 900000

variable {h b w i a : ℕ} {p : Profile h b} {u : p.Ticket} {y : Data R}

namespace Seek

def lane : Layout 17 R where
  reg i := ⟨264+i.val,by unfold R;omega⟩
  base := 281
  temp := 282
  inj := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  base_ne := fun i e => by
    have := congrArg Fin.val e
    change 281 = 264+i.val at this
    omega
  temp_ne := fun i e => by
    have := congrArg Fin.val e
    change 282 = 264+i.val at this
    omega
  sep := by decide

def args : List (Arg R) :=
  [.const 264 0,.const 265 1,.copy 266 96,.copy 267 110,.copy 268 108,
   .bin .add 269 166 80,.copy 270 260,.bin .sub 271 261 265,
   .const 272 0,.const 273 1,.bin .sub 274 267 265,.bin .add 274 67 274,.bin .add 274 274 266,
   .const 275 0,.const 276 0,.const 277 0,.const 278 0,.const 279 0,.const 280 0,.const 281 0]

theorem arg_view (f : Resident p u w y) (lev : y.regs 260 = i) (arg : y.regs 261 = a) :
    Link.View lane w 0 (start p y i a).data (Arg.eval y args) := by
  refine ⟨?_,rfl,?_⟩
  · intro r
    fin_cases r <;> first | rfl | exact lev | exact f.height | exact f.offset | exact f.levels_eq | exact congrArg (·-1) arg | skip
    change y.regs 67+(y.regs 110-1)+y.regs 96 = firstPlan p (y.regs 67)
    rw [f.levels_eq,f.height]
    rfl
  intro a _
  rw [Arg.mem,zero_add]
  rfl

theorem setup (f : Resident p u w y) (hy : y.Bounded w) (lev : y.regs 260 = i)
    (arg : y.regs 261 = a) (hi : i < levels p.H) (ha : a ∈ starts p.H p.r (i+1)) :
    Arg.Safe w y args ∧ (start p y i a).data.Bounded w := by
  have fr : Fits w p.r := f.offset ▸ hy.1 108
  have fl : Fits w (levels p.H) := f.levels_eq ▸ hy.1 110
  have fh : Fits w p.H := f.height ▸ hy.1 96
  have fi : Fits w i := lev ▸ hy.1 260
  have fa : Fits w (a-1) := (hy.1 261).of_le (by omega)
  have fb : Fits w (y.regs 166+y.regs 80) := f.input.fb.of_le (Nat.le_add_right _ _)
  have f1 := RadixStep.small f.bits (show 1 ≤ h+b+3 by omega)
  have f0 := f1.of_le (Nat.zero_le _)
  have fe : Fits w (firstPlan p (y.regs 67)) :=
    (f.split hi ha).addr.of_le (by unfold splitAddr;omega)
  have last : Fits w (y.regs 67+(y.regs 110-1)+y.regs 96) := by
    rw [f.levels_eq,f.height]
    exact fe
  refine ⟨⟨f0,f1,True.intro,True.intro,True.intro,fb,True.intro,
    (hy.1 261).of_le (Nat.sub_le _ 1),f0,f1,(hy.1 110).of_le (Nat.sub_le _ 1),
    last.of_le (Nat.le_add_right _ _),last,f0,f0,f0,f0,f0,f0,f0,True.intro⟩,
    ?_,hy.2⟩
  intro j
  fin_cases j <;> first | exact fr | exact fl | exact fh | exact fi | exact fa | exact fb | exact f1 | exact f0 | exact fe

theorem away {t : Data 17} {n : ℕ} {z : Data R} (ret : Link.Return lane args 277 w 0 y t n z)
    (j : Fin R) (avoid : j.val < 264 ∨ 285 < j.val) : z.regs j = y.regs j := by
  apply ret.away
  · rintro rfl
    exact absurd avoid (by decide)
  · rintro rfl
    exact absurd avoid (by decide)
  · rintro l rfl
    change 264+l.val < 264 ∨ 285 < 264+l.val at avoid
    omega
  · rintro b hb rfl
    have rng : ∀ v ∈ args, 264 ≤ v.dest.val ∧ v.dest.val ≤ 285 := by
      simp [args,Arg.dest];decide
    have := rng b hb
    omega

end Seek

def splitPtr := Link.call Seek.lane Seek.args Seek.program 0 277

theorem splitPtr_good : splitPtr.Good := Link.call_good _ _ Seek.fixed _ _

theorem offset_split (d : Resident p u w y) (hy : y.Bounded w) (lev : y.regs 260 = i)
    (arg : y.regs 261 = a) (hi : i < levels p.H) (ha : a ∈ starts p.H p.r (i+1)) :
    ∃ z t, splitPtr.RunsTo w y z t ∧ Live w h y z t ∧ z.regs 277 = splitAddr p (y.regs 67) i a := by
  obtain ⟨x,n,r,eq,le⟩ := Seek.read d hi ha
  have stop : step w Seek.program (x.atPC (Seek.cache p y i a) y.mem 31) = .halt x.ptr :=
    step_halt (i := 10) rfl
  have ⟨ok,hx⟩ := Seek.setup d hy lev arg hi ha
  obtain ⟨z,run,ret⟩ := Link.invoke (W:=w) (off:=0) (by simp) Seek.fixed.2 ok hx
    (Seek.arg_view d lev arg) r stop 277
  refine ⟨z,_,run,⟨ret.native rfl hx r,Seek.away ret,(run (Link.At.whole _)).bounded hy,?_⟩,
    ret.reg.trans eq⟩
  change 20+2*(n+1)+2 ≤ _
  omega

end DFVS.Flat.TicketQuery

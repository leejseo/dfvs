import TicketQueryRun

/-! # An address map into the two live profile rows -/
namespace DFVS.Flat.TicketQuery
open Cslib.WordRAM RowControl
open Link (Arg Segment Layout)
open TicketPatch (R)

set_option maxRecDepth 4000
set_option maxHeartbeats 900000

variable {h b i j w : ℕ} {y z : Data R} {p : Profile h b} {span : Bool}

/-- Only the fields needed to read the rows persist across queries. -/
structure Record (p : Profile h b) (w : ℕ) (y : Data R) : Prop where
  bits : RamTicket.wordBits h b ≤ w
  height : y.regs 96 = p.H
  levels_eq : y.regs 110 = levels p.H
  offset : y.regs 108 = p.r
  prior : y.regs 80 ≤ y.regs 81
  rows : ProfileParse.Rows y.mem (y.regs 166+y.regs 80) (y.regs 166+y.regs 81) p
  row_end : Fits w (y.regs 166+y.regs 81+(h+b)+1)

theorem of_loaded {x : RamTicket.Outer h b} {u : p.Ticket} (lib : TicketPatch.Loaded w y x p u)
    (bits : RamTicket.wordBits h b ≤ w) : Record p w y :=
  ⟨bits,lib.height,lib.levels_eq,lib.offset,by rw [lib.first,lib.second]; omega,lib.rows,lib.row_end⟩

theorem Record.frame (f : Record p w y) (mem : z.mem = y.mem)
    (keep : ∀ i : Fin R, i.val < 167 → z.regs i = y.regs i) : Record p w z := by
  refine ⟨f.bits,?_,?_,?_,?_,?_,?_⟩
  · rw [keep 96 (by decide),f.height]
  · rw [keep 110 (by decide),f.levels_eq]
  · rw [keep 108 (by decide),f.offset]
  · rw [keep 80 (by decide),keep 81 (by decide)]
    exact f.prior
  · rw [mem,keep 166 (by decide),keep 80 (by decide),keep 81 (by decide)]
    exact f.rows
  · rw [keep 166 (by decide),keep 81 (by decide)]
    exact f.row_end

def Record.input (f : Record p w y) : Input h b where
  p := p
  w := w
  base := y.regs 166+y.regs 80
  z := y.regs 166+y.regs 81
  hw := f.bits
  fb := f.row_end.of_le (by have := f.prior; have := p.ht; omega)
  fz := f.row_end.of_le (by have := p.ht; omega)

def lane : Layout 19 R where
  reg i := ⟨264+i.val,by unfold R;omega⟩
  base := 283
  temp := 284
  inj := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  base_ne := fun i e => by
    have := congrArg Fin.val e
    change 283 = 264+i.val at this
    omega
  temp_ne := fun i e => by
    have := congrArg Fin.val e
    change 284 = 264+i.val at this
    omega
  sep := by decide

def args (span : Bool) : List (Arg R) :=
  [.const 264 0,.const 265 1,
   .bin .add 266 166 80,.bin .add 267 166 81,
   .copy 268 96,.copy 269 110,.copy 270 108,
   .const 271 0,.const 272 1,.const 273 0,.const 274 0,.const 275 0,.const 276 0,
   if span then .bin .sub 277 261 265 else .const 277 0,
   .const 278 0,.const 279 0,.const 280 0,.const 281 0,.copy 282 260,.const 283 0]

def query (span : Bool) := Link.call lane (args span) (code span) 68 285

theorem query_good (span : Bool) : (query span).Good := Link.call_good _ _ (fixed span) _ _

theorem Record.bound (f : Record p w y) (hy : y.Bounded w) (hi : i ≤ levels p.H)
    (hj : j ≤ p.H) : (source f.input y.mem i j).data.Bounded w := by
  let g := f.input
  have fr : Fits g.w g.p.r :=
    (g.period (Nat.sub_le (levels g.p.H) 1)).of_le (offset_lt _ _).le
  have fi := g.level.of_le (show i ≤ levels g.p.H from hi)
  have fz := g.fz.of_le (Nat.le_add_right g.z g.p.H)
  have fb := g.fb.of_le (Nat.le_add_right g.base g.p.H)
  have fo := RadixStep.small f.bits (show 1 ≤ h+b+3 by omega)
  have fn := fo.of_le (Nat.zero_le _)
  refine ⟨?_,hy.2⟩
  intro i
  fin_cases i <;> first
    | exact fr
    | exact fi
    | exact fz
    | exact fb
    | exact g.level
    | exact g.layer le_rfl
    | exact g.layer hj
    | exact fo
    | exact fn

theorem Record.view (f : Record p w y) (lev : y.regs 260 = i)
    (arg : (if span then y.regs 261 - 1 else 0) = j) :
    Link.View lane w 0 (source f.input y.mem i j).data (Arg.eval y (args span)) := by
  refine ⟨?_,?_,?_⟩
  · intro r
    cases span <;> fin_cases r <;> first
      | rfl
      | exact lev
      | exact arg
      | exact f.height
      | exact f.offset
      | exact f.levels_eq
  · cases span <;> rfl
  · intro a _
    rw [Arg.mem,zero_add]
    rfl

theorem Record.safe (f : Record p w y) (hj : j ≤ p.H)
    (arg : (if span then y.regs 261 - 1 else 0) = j) : Arg.Safe w y (args span) := by
  have fo := RadixStep.small f.bits (show 1 ≤ h+b+3 by omega)
  have fn := fo.of_le (Nat.zero_le _)
  have fb : Fits w (y.regs 166 + y.regs 80) := f.input.fb.of_le (Nat.le_add_right _ _)
  have fz : Fits w (y.regs 166 + y.regs 81) := f.input.fz.of_le (Nat.le_add_right _ _)
  have fj : Fits w (if span then y.regs 261 - 1 else 0) := arg.symm ▸ f.input.layer hj
  cases span <;> repeat' first
    | exact True.intro
    | exact fn
    | exact fo
    | exact fb
    | exact fz
    | exact fj
    | apply And.intro

theorem outside {x : Data 19} {n : ℕ} (ret : Link.Return lane (args span) 285 w 0 y x n z)
    (r : Fin R) (avoid : r.val < 264 ∨ 285 < r.val) : z.regs r = y.regs r := by
  apply ret.away
  · rintro rfl
    exact absurd avoid (by decide)
  · rintro rfl
    exact absurd avoid (by decide)
  · rintro a rfl
    change 264+a.val < 264 ∨ 285 < 264+a.val at avoid
    omega
  · rintro a ha rfl
    have rng : ∀ b ∈ args span, 264 ≤ b.dest.val ∧ b.dest.val ≤ 285 := by
      cases span <;> simp [args,Arg.dest] <;> decide
    have := rng a ha
    omega

theorem word {x : Data 19} {n : ℕ} (ret : Link.Return lane (args span) 285 w 0 y x n z)
    (r : Fin 19) : z.regs (lane.reg r) = x.regs r := by
  obtain ⟨m,hv,fr,_,rfl⟩ := ret.data
  have e : lane.reg r ≠ 285 := by
    intro he
    have := congrArg Fin.val he
    change 264+r.val = 285 at this
    omega
  rw [Data.set_regs,Function.update_of_ne e,hv.regs]

end DFVS.Flat.TicketQuery

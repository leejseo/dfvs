import TicketQueryArgs

/-! # Fixed register calls for anchor counts and interval statistics -/
namespace DFVS.Flat.TicketQuery
open Cslib.WordRAM RowControl
open Link (Arg Segment Layout)
open TicketPatch (R)

variable {h b i j a t w : ℕ} {y z : Data R} {p : Profile h b} {span : Bool}

/-- All queries leave the scheduler and graph worker outside the reserved
    register range untouched. -/
structure Live (w h : ℕ) (y z : Data R) (t : ℕ) : Prop where
  mem : z.mem = y.mem
  frame : ∀ r : Fin R, r.val < 264 ∨ 285 < r.val → z.regs r = y.regs r
  bounded : z.Bounded w
  time : t ≤ 100*(h+1)

theorem Live.record (l : Live w h y z t) (r : Record p w y) : Record p w z :=
  r.frame l.mem fun i hi => l.frame i (.inl (by omega))

theorem Record.keep (f : Record p w y) (mem : ∀ a, y.regs 166 ≤ a → z.mem a = y.mem a)
    (keep : ∀ i : Fin R, i.val < 167 → z.regs i = y.regs i) : Record p w z := by
  refine ⟨f.bits,?_,?_,?_,?_,?_,?_⟩
  · rw [keep 96 (by decide),f.height]
  · rw [keep 110 (by decide),f.levels_eq]
  · rw [keep 108 (by decide),f.offset]
  · rw [keep 80 (by decide),keep 81 (by decide)]
    exact f.prior
  · rw [keep 166 (by decide),keep 80 (by decide),keep 81 (by decide)]
    exact ⟨fun i hi le => (mem _ (by omega)).trans (f.rows.width i hi le),
      fun i hi le => (mem _ (by omega)).trans (f.rows.size i hi le)⟩
  · rw [keep 166 (by decide),keep 81 (by decide)]
    exact f.row_end

structure Output (p : Profile h b) (w : ℕ) (span : Bool) (i a : ℕ)
    (y z : Data R) (t : ℕ) : Prop extends Live w h y z t where
  short : t ≤ 50*(h+1)
  period_low : z.regs 273 = period i
  residue_low : z.regs 274 = p.r%period i
  value : z.regs 280 = if span then p.sizeAt i a else p.count i
  more : span = true → z.regs 275 = period (i+1) ∧ z.regs 276 = p.r%period (i+1) ∧
    z.regs 277 = stop p.H p.r (i+1) a ∧ z.regs 279 = p.budgetAt i a

theorem invoke (f : Record p w y) (hy : y.Bounded w) (lev : y.regs 260 = i)
    (hi : i ≤ levels p.H) (hj : j ≤ p.H)
    (arg : (if span then y.regs 261 - 1 else 0) = j)
    (hit : Result f.input y.mem span i j) :
    ∃ z t, (query span).RunsTo w y z t ∧ Output p w span i (j+1) y z t := by
  obtain ⟨x,n,r,halt,ans,le⟩ := hit
  have hx := f.bound hy hi hj
  obtain ⟨z,run,ret⟩ := Link.invoke (W := w) (off := 0) (by simp) (fixed span).2
    (f.safe hj arg) hx (f.view lev arg) r halt 285
  refine ⟨z,_,run,⟨⟨(ret.native rfl hx r).trans ans.mem,outside ret,?_,?_⟩,
    ?_,(word ret 9).trans ans.period_low,(word ret 10).trans ans.residue_low,
    (word ret 16).trans ans.value,?_⟩⟩
  · exact (run (Link.At.whole _)).bounded hy
  · change n ≤ 4*i + 16*p.H + 13 at le
    have := RamTicket.level_bound p
    have := p.ht
    change 20+2*(n+1)+2 ≤ _
    omega
  · change n ≤ 4*i + 16*p.H + 13 at le
    have := RamTicket.level_bound p
    have := p.ht
    change 20+2*(n+1)+2 ≤ _
    omega
  intro yes
  obtain ⟨v,r,k,bud⟩ := ans.more yes
  exact ⟨(word ret 11).trans v,(word ret 12).trans r,(word ret 13).trans k,(word ret 15).trans bud⟩

theorem anchor_query (f : Record p w y) (hy : y.Bounded w) (lev : y.regs 260 = i)
    (hi : i ≤ levels p.H) :
    ∃ z t, (query false).RunsTo w y z t ∧ Live w h y z t ∧ z.regs 280 = p.count i ∧
      z.regs 273 = period i ∧ z.regs 274 = p.r%period i := by
  obtain ⟨z,t,run,out⟩ := invoke (span := false) (j := 0) f hy lev hi (Nat.zero_le _) rfl
    (count hi f.rows)
  exact ⟨z,t,run,out.toLive,out.value,out.period_low,out.residue_low⟩

theorem interval_query (f : Record p w y) (hy : y.Bounded w) (lev : y.regs 260 = i)
    (start : y.regs 261 = a) (hi : i < levels p.H) (ha : a ∈ starts p.H p.r (i+1)) :
    ∃ z t, (query true).RunsTo w y z t ∧ Live w h y z t ∧ z.regs 280 = p.sizeAt i a ∧
      z.regs 279 = p.budgetAt i a ∧ z.regs 277 = stop p.H p.r (i+1) a ∧
      z.regs 273 = period i ∧ z.regs 274 = p.r%period i ∧
      z.regs 275 = period (i+1) ∧ z.regs 276 = p.r%period (i+1) := by
  have ha' := mem_starts.mp ha
  obtain ⟨z,t,run,out⟩ := invoke (span := true) (j := a-1) f hy lev hi.le
    (by omega) (by rw [start]; rfl) (interval hi ha f.rows)
  rw [Nat.sub_add_cancel ha'.1] at out
  obtain ⟨v,r,k,bud⟩ := out.more rfl
  exact ⟨z,t,run,out.toLive,out.value,bud,k,out.period_low,out.residue_low,v,r⟩

end DFVS.Flat.TicketQuery

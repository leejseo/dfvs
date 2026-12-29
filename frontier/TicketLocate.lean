import TicketQuery

/-! # Locating an arbitrary layer by rounding to the offset residue -/
namespace DFVS.Flat.TicketQuery
open Cslib.WordRAM Finset
open Link (Arg Segment)
open TicketPatch (R)
open private next_spec from DFVS.Hierarchy

variable {h b i j a t w H r : ℕ} {y z : Data R} {p : Profile h b}

def edge (H r i j : ℕ) : ℕ :=
  j + period i - (j + period i - (if i < levels H then r%period i else 1))%period i

private theorem gap {a e t : ℕ} (lt : a < e) (same : a%t = e%t) : a+t ≤ e := by
  by_contra! h
  have hmm : (a-a)%t = (e-a)%t := Nat.ModEq.sub_right le_rfl lt.le same
  rw [Nat.mod_eq_of_lt (show e-a < t by omega),Nat.sub_self,Nat.zero_mod] at hmm
  omega

theorem endpoints (hi : i ≤ levels H) (hj : j ∈ Icc 1 H) :
    max 1 (edge H r i j - period i) = locate H r i j ∧
    min H (edge H r i j - 1) = stop H r i (locate H r i j) := by
  let a := locate H r i j
  let t := period i
  let e := edge H r i j
  obtain ⟨ha,ha'⟩ := locate_spec (r := r) (i := i) hj
  have ⟨a1,aH,ad⟩ := mem_starts.mp ha
  have ⟨aj,js⟩ := mem_Icc.mp ha'
  have ⟨j1,jH⟩ := mem_Icc.mp hj
  have ⟨as',sH⟩ := stop_bounds ha
  change max 1 (e-t) = a ∧ min H (e-1) = stop H r i a
  rcases hi.eq_or_lt with eq|lt
  · have hp : H ≤ t := by unfold t;rw [eq];exact le_period_levels H
    have he : e = t+1 := by
      unfold e edge
      rw [if_neg eq.not_lt,show j+period i-1 = j-1+t by unfold t;omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (show j-1<t by omega)]
      unfold t at *
      omega
    have h1 : a = 1 := ad.resolve_right (by omega)
    rw [h1,eq,stop_root (by omega)]
    rw [he]
    unfold t at *
    omega
  have he : e%t = r%t := by
    have h := Nat.mod_add_div (j+t-r%t) t
    have hr := Nat.mod_lt r (show 0 < t from period_pos _)
    have eq : e = r%t + t*((j+t-r%t)/t) := by
      unfold e edge
      rw [if_pos lt]
      unfold t at *
      omega
    simp [eq]
  have lo : j < e := by
    have hr := Nat.mod_lt (j+t-r%t) (show 0 < t from period_pos _)
    unfold e edge
    rw [if_pos lt]
    unfold t at *
    omega
  have up : e ≤ j+t := Nat.sub_le _ _
  have prev : e-t ≤ a := by
    by_contra! h
    have hx : e-t ∈ starts H r i := by
      refine mem_starts.mpr ⟨by unfold a at *;omega,by omega,.inr ⟨lt,?_⟩⟩
      have heq : (e-t)%t = e%t := by
        conv => rhs; rw [← Nat.sub_add_cancel (show t ≤ e by omega)]
        rw [Nat.add_mod_right]
      exact heq.trans he
    have := stop_lt ha hx h
    omega
  have left : max 1 (e-t) = a := by
    rcases ad with h|⟨_,h⟩
    · unfold a at *
      omega
    have := gap (aj.trans_lt lo) (h.trans he.symm)
    unfold a t at *
    omega
  refine ⟨left,?_⟩
  have su : stop H r i a < e := by
    by_cases ec : e ≤ H
    · exact stop_lt ha (mem_starts.mpr ⟨by omega,ec,.inr ⟨lt,he⟩⟩) (aj.trans_lt lo)
    unfold a at *
    omega
  rcases (next_spec ha).2 with h|h
  · unfold a at *
    omega
  have heq : stop H r i a + 1 = e := by
    by_contra ne
    have h' := (mem_starts.mp h).2.2.resolve_left (by omega)
    have := gap (a:=stop H r i a+1) (show stop H r i a + 1 < e by omega) (h'.2.trans he.symm)
    unfold t a at *
    omega
  unfold a at *
  omega

theorem room (f : Record p w y) (hi : i ≤ levels p.H) (hj : j ≤ p.H) :
    Fits w (j+period i) := by
  have h1 : j ≤ 2^(2*h) := (hj.trans p.ht).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have h2 := RamTicket.period_bound p hi
  have h3 := f.bits
  unfold RamTicket.wordBits at h3
  exact lt_of_le_of_lt
    (show j+period i ≤ 2^(2*h+1) by rw [pow_succ];omega)
    (Nat.pow_lt_pow_right (by decide) (by omega))

def mark : List (Arg R) :=
  [.const 264 1,.bin .sub 265 110 260,.bin .sub 265 264 265,.bin .sub 266 264 265,
   .bin .mul 266 266 274,.bin .add 266 266 265,
   .bin .add 267 261 273,.bin .sub 268 267 266,.bin .mod 268 268 273,.bin .sub 267 267 268,
   .bin .sub 279 267 273,.bin .sub 279 279 264,.bin .add 279 279 264,
   .bin .sub 277 267 264,.bin .sub 277 96 277,.bin .sub 277 96 277]

def locator := (query false).seq (Segment.assignments mark)

theorem locator_good : locator.Good :=
  (query_good false).seq (Segment.assignments_good _)

def target (L i u : ℕ) := (1 - (1 - (L - i))) * u + (1 - (L - i))

theorem target_eq (L i u : ℕ) : target L i u = if i < L then u else 1 := by
  unfold target
  split
  · rw [show 1 - (L - i) = 0 by omega]
    simp
  · rw [show L - i = 0 by omega]
    simp

theorem mark_ok (f : Record p w y) (lev : y.regs 260 = i) (arg : y.regs 261 = j)
    (hi : i ≤ levels p.H) (hj : j ∈ Icc 1 p.H)
    (t : y.regs 273 = period i) (u : y.regs 274 = p.r%period i) :
    Arg.Safe w y mark ∧
    (Arg.eval y mark).regs 279 = locate p.H p.r i j ∧
    (Arg.eval y mark).regs 277 = stop p.H p.r i (locate p.H p.r i j) := by
  let L := y.regs 110
  let k := y.regs 260
  let a := y.regs 261
  let x := y.regs 273
  let d := y.regs 274
  let e := a+x-(a+x-target L k d)%x
  have he : e = edge p.H p.r i j := by
    unfold e a x L k d
    rw [target_eq,f.levels_eq,t,u,lev,arg]
    rfl
  have f1 := RadixStep.small f.bits (show 1 ≤ h+b+3 by omega)
  have fL : Fits w L := by unfold L; rw [f.levels_eq]; exact f.input.level
  have fH : Fits w (y.regs 96) := by rw [f.height]; exact f.input.layer le_rfl
  have ft : Fits w (a+x) := by unfold a x; rw [arg,t]; exact room f hi (mem_Icc.mp hj).2
  have fu : Fits w (target L k d) := by
    rw [target_eq]
    split
    · exact ft.of_le ((show d ≤ x by unfold d x; rw [t,u]; exact (Nat.mod_lt _ (period_pos _)).le).trans
                        (Nat.le_add_left _ _))
    · exact f1
  have fe : Fits w e := ft.of_le (Nat.sub_le _ _)
  have ⟨hs,ht⟩ := endpoints (r:=p.r) hi hj
  refine ⟨?_,?_,?_⟩
  · refine ⟨f1,fL.of_le (Nat.sub_le L k),f1.of_le (Nat.sub_le 1 (L-k)),
      f1.of_le (Nat.sub_le 1 (1-(L-k))),?_,fu,ft,
      ft.of_le (Nat.sub_le (a+x) (target L k d)),
      ft.of_le ((Nat.mod_le (a+x-target L k d) x).trans (Nat.sub_le _ _)),fe,
      fe.of_le (Nat.sub_le e x),fe.of_le ((Nat.sub_le (e-x) 1).trans (Nat.sub_le _ _)),
      ?_,fe.of_le (Nat.sub_le e 1),fH.of_le (Nat.sub_le _ (e-1)),
      fH.of_le (Nat.sub_le _ (y.regs 96-(e-1))),True.intro⟩
    · exact fu.of_le (Nat.le_add_right ((1 - (1 - (L - k))) * d) (1 - (L - k)))
    · change Fits w (e-x-1+1)
      rw [show e-x-1+1 = max 1 (e-x) by omega,he,show x = period i from t,hs]
      exact f.input.layer (mem_starts.mp (locate_spec (r:=p.r) (i:=i) hj).1).2.1
  · change e-x-1+1 = _
    rw [show e-x-1+1 = max 1 (e-x) by omega,he,show x = period i from t,hs]
  · change y.regs 96-(y.regs 96-(e-1)) = _
    rw [f.height,he,← ht]
    omega

theorem locate_query (f : Record p w y) (hy : y.Bounded w) (lev : y.regs 260 = i)
    (arg : y.regs 261 = j) (hi : i ≤ levels p.H) (hj : j ∈ Icc 1 p.H) :
    ∃ z t, locator.RunsTo w y z t ∧ Live w h y z t ∧ z.regs 279 = locate p.H p.r i j ∧
      z.regs 277 = stop p.H p.r i (locate p.H p.r i j) := by
  obtain ⟨m,n,run,out⟩ := invoke (span := false) (j := 0) f hy lev hi (Nat.zero_le _) rfl
    (count hi f.rows)
  have live := out.toLive
  obtain ⟨ok,l,r⟩ := mark_ok (live.record f) ((live.frame _ (by decide)).trans lev)
    ((live.frame _ (by decide)).trans arg) hi hj out.period_low out.residue_low
  have exec := run.seq (Segment.assign ok)
  refine ⟨_,_,exec,⟨(Arg.mem _ _).trans live.mem,?_,(exec (Link.At.whole _)).bounded hy,?_⟩,l,r⟩
  · intro k hk
    rw [Arg.away,live.frame k hk]
    rintro a ha rfl
    have rng : ∀ b ∈ mark, 264 ≤ b.dest.val ∧ b.dest.val ≤ 285 := by
      simp [mark,Arg.dest]; decide
    have := rng a ha
    omega
  change n+16 ≤ _
  have := out.short
  omega

end DFVS.Flat.TicketQuery

import TicketSeekCode

/-! # One level of the address scan, including the incomplete final row -/
namespace DFVS.Flat.TicketQuery.Seek
open Cslib.WordRAM Finset
open TicketPatch (R)

variable {h b w i a k m j e : ℕ} {p : Profile h b} {y : Data R}

def cache (p : Profile h b) (y : Data R) (i a : ℕ) : Cache :=
  ⟨p.H,levels p.H,p.r,y.regs 166+y.regs 80,i,a-1⟩

def stage (p : Profile h b) (k m j e tmp : ℕ) : Reg :=
  ⟨k,tower (k+1),e,period k,period (k+1),p.r%period (k+1),m,j,tmp⟩

abbrev atStage (p : Profile h b) (y : Data R) (i a k m j e tmp pc : ℕ) :=
  (stage p k m j e tmp).atPC (cache p y i a) y.mem pc

theorem adjust (f : Record p w y) (hk : k < levels p.H)
    (ok : Fits w (e + extra p k j)) (i a m tmp : ℕ) :
    ∃ u t, Runs w program (atStage p y i a k m j e tmp 19)
      (atStage p y i a k m j (e+extra p k j) u 26) t ∧ t ≤ 6 := by
  let c := cache p y i a
  let x := stage p k m j e tmp
  have fl : Fits w (k+1) := f.input.level.of_le hk
  have fv : Fits w (j%period (k+1)) :=
    (f.input.period hk).of_le (Nat.mod_lt _ (period_pos _)).le
  unfold extra at *
  split
  next h => exact ⟨tmp,_,skipOne c y.mem x h,by decide⟩
  next h =>
    split
    next u => exact ⟨k+1,_,skipRoot c y.mem x h fl u,by decide⟩
    next u =>
      split
      next l =>
        rw [if_neg h,if_neg u,if_pos l] at ok
        exact ⟨j%period (k+1),_,increment c y.mem x h fl u fv l ok,le_rfl⟩
      next l => exact ⟨j%period (k+1),_,skipOther c y.mem x h fl u fv l,le_rfl⟩

def quota (p : Profile h b) (k j m : ℕ) :=
  ∑ r ∈ Icc j m, if r%period k = p.r%period k then p.w r else 0

theorem quota_step (sel : j%period k = p.r%period k) (hm : j ≤ m) :
    quota p k j m = p.w j + quota p k (j+period k) m := by
  have he : Icc j m = insert j (Icc (j+1) m) := by
    ext
    simp;omega
  have eq : quota p k (j+period k) m = quota p k (j+1) m := by
    refine sum_subset (Icc_subset_Icc (Nat.add_le_add_left (period_pos _) _) le_rfl) ?_
    intro r hr h
    rw [mem_Icc] at hr h
    have he := item_gap sel hr.1 (by omega)
    unfold item at he
    split at he <;> split <;> omega
  rw [eq,quota,quota,he,sum_insert (by simp),if_pos sel]

theorem scan {j e : ℕ} (f : Record p w y) (hk : k < levels p.H)
    (hm : m ≤ p.H) (lo : 1 ≤ j) (sel : j%period k = p.r%period k)
    (ok : Fits w (e + suffix p k j m)) (i a tmp : ℕ) :
    ∃ u l t, Runs w program (atStage p y i a k m j e tmp 14)
      (atStage p y i a k m l (e+suffix p k j m) u 28) t ∧
      t ≤ 13 * quota p k j m + 1 := by
  let c := cache p y i a
  let x := stage p k m j e tmp
  by_cases endRow : m < j
  · rw [show suffix p k j m = 0 by simp [suffix,Icc_eq_empty_of_lt endRow]]
    exact ⟨tmp,j,_,close c y.mem x endRow,by omega⟩
  have hj := (not_lt.mp endRow).trans hm
  have pos := p.pos j (mem_Icc.mpr ⟨lo,hj⟩)
  have next := period_pos k
  have word : y.mem (c.base+(j-1)) = p.w j := f.rows.width j lo hj
  rw [suffix_step sel (not_lt.mp endRow)] at ok ⊢
  have add : Fits w (e + y.mem (c.base+(j-1))) := by rw [word];exact ok.of_le (by omega)
  have addr : Fits w (c.base + (j-1)) :=
    f.input.fb.of_le (Nat.add_le_add_left ((Nat.sub_le _ _).trans hj) _)
  have read : Runs w program (x.atPC c y.mem 14)
      (atStage p y i a k m j (e+p.w j) (p.w j) 19) 5 := by
    have run := more c y.mem x endRow (f.input.layer ((Nat.sub_le j 1).trans hj)) addr add
    change Runs w program _ (atStage p y i a k m j (e+y.mem (c.base+(j-1)))
      (y.mem (c.base+(j-1))) 19) 5 at run
    rw [word] at run
    exact run
  obtain ⟨v,r,mid,le⟩ := adjust (j := j) (e := e+p.w j) f hk (ok.of_le (by omega)) i a m (p.w j)
  have inc := advance c y.mem (stage p k m j (e+p.w j+extra p k j) v) (room f hk.le hj)
  have eq : (j+period k)%period k = p.r%period k := (Nat.add_mod_right ..).trans sel
  obtain ⟨u,l,t,tr,bound⟩ := scan (j:=j+period k) (e:=e+p.w j+extra p k j)
    f hk hm (by omega) eq (ok.of_le (by omega)) i a v
  rw [quota_step sel (not_lt.mp endRow)]
  refine ⟨u,l,5+r+2+t,?_,by omega⟩
  rw [← add_assoc,← add_assoc]
  exact ((read.trans mid).trans inc).trans tr
termination_by m+1-j
decreasing_by omega

theorem row (f : Record p w y) (x : Reg) (hk : x.k < levels p.H)
    (ht : x.t = tower x.k) (hc : Closed p x.k x.m) (hm : 1 ≤ x.m)
    (ok : Fits w (x.ptr+rowWords p x.k x.m)) (i a : ℕ) :
    ∃ (z : Reg) (t : ℕ), Runs w program (x.atPC (cache p y i a) y.mem 4) (z.atPC (cache p y i a) y.mem 28) t ∧
      z.k = x.k ∧ z.t = tower (x.k+1) ∧ z.ptr = x.ptr + rowWords p x.k x.m ∧
      t ≤ 13*p.count x.k + 10 := by
  let c := cache p y i a
  have fu : Fits w (x.t*x.t) := by rw [ht,RowControl.square];exact f.input.period hk.le
  have ft : Fits w (1<<<x.t) := by rw [ht,RowControl.shift];exact f.input.tower hk
  have fv : Fits w ((1<<<x.t)*(1<<<x.t)) := by
    rw [ht,RowControl.shift,RowControl.square]
    exact f.input.period hk
  rw [tally hk hc hm,← add_assoc] at ok ⊢
  let z := stage p x.k x.m (p.r%period x.k) (x.ptr+1) x.tmp
  have first : Runs w program (x.atPC c y.mem 4) (z.atPC c y.mem 11) 7 := by
    have tr := beginLevel c y.mem x (by omega) (ok.of_le (Nat.le_add_right _ _)) fu ft fv
      (fv.of_le (by rw [ht,RowControl.shift,RowControl.square];exact (Nat.mod_lt _ (period_pos _)).le))
      (fu.of_le (by rw [ht,RowControl.square];exact (Nat.mod_lt _ (period_pos _)).le))
    rw [ht,RowControl.shift,RowControl.square,RowControl.square] at tr
    exact tr
  have second : Runs w program (z.atPC c y.mem 11)
      (atStage p y i a x.k x.m (initial p.r x.k) (x.ptr+1) x.tmp 14) 2 := by
    unfold initial
    split
    next he => exact fromZero c y.mem z he
    next he => exact fromRest c y.mem z he
  have ⟨lo,up,sel⟩ := initial_ok p.r x.k
  obtain ⟨u,l,t,tr,bound⟩ := scan f hk hc.1 lo sel ok i a x.tmp
  have limit : quota p x.k (initial p.r x.k) x.m ≤ p.count x.k :=
    sum_le_sum_of_subset (Icc_subset_Icc lo hc.1)
  exact ⟨_,_,(first.trans second).trans tr,rfl,rfl,rfl,by omega⟩

end DFVS.Flat.TicketQuery.Seek

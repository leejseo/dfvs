import Timeline

/-! # Reuse of the active region between sibling calls -/
namespace DFVS.Flat.Slots
open Cslib.WordRAM Induce Indexed.RecControl

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {p : Indexed.Division V}
  {q j i z : ℕ} {M N : Mem} {t : Indexed.RecControl.Task V}

/-- The loaded graph may be overwritten. In older saved regions the only
possible change is at the caller-specified output bank. -/
theorem visit (hs : Space (width q) q j) (ht : Works q (j+stride q) key t)
    (hn : Keys.Names key q) (hv : t.d.vol ≤ q) (hm : Words (width q) M)
    (hg : GraphAt M key t.d i) (hl : j+8*q ≤ i)
    (hu : i+(pack key t.d).length ≤ j+stride q)
    (hz : z+q ≤ j+8*q) (hd : 7*q+q ≤ z ∨ z+q ≤ 7*q) :
    ∃ N, Path q M N (tree t).events (64*t.search.time + 25*t.d.vol) ∧
      Words (width q) N ∧ Reply N key t.search.val z ∧
      ∀ a, stride q ≤ a → a < j+stride q → a < z ∨ z+q ≤ a → N a = M a := by
  obtain ⟨U,u,hg',hk⟩ := hs.load hv hg hl hu
  obtain ⟨T,r,hw,hkeep,ans⟩ := ht U (u.fits hs.one hm) hg'
  have h := hk.trans hkeep
  have hj := hs.above
  have g : GraphAt T key t.d i :=
    Block.HoldsList.frame hg (h.sub (by omega) hu)
  obtain ⟨N,c,m,hc,hf,hr⟩ := hs.answer t.hd hn g hl hu hd (by omega) hz ans
  refine ⟨N,?_,m.fits hs.one hw,hr,fun a ha hb hz => (hf a hz).trans (h a ha hb)⟩
  have path := Path.seq (.move u) (r.seq (.move m))
  simp only [List.nil_append,List.append_nil] at path
  refine path.mono ?_
  rw [length_pack,Indexed.Data.vol]
  omega

section
variable {A B : Type} {a : Indexed.RecControl.Task A} {b : Indexed.RecControl.Task B}
  {ka : A → ℕ} {kb : B → ℕ}

def children (a : Indexed.RecControl.Task A) (ka : A → ℕ)
    (b : Indexed.RecControl.Task B) (kb : B → ℕ) :=
  pack ka a.d ++ pack kb b.d

/-- After loading both tasks the suspended parent is recovered from the
saved region. The active reply banks are untouched by this last transfer. -/
theorem siblings (hs : Space (width q) q j)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (ha : Keys.Names ka q) (hb : Keys.Names kb q)
    (va : a.d.vol ≤ d.vol) (vb : b.d.vol ≤ d.vol)
    (wa : Works q (j+stride q) ka a) (wb : Works q (j+stride q) kb b)
    (hm : Words (width q) M) (hg : Snapshot q j M key d p (children a ka b kb)) :
    ∃ N, Path q M N ((tree a).events ++ .right :: (tree b).events)
        (64*a.search.time + 64*b.search.time + 120*d.vol) ∧
      Words (width q) N ∧ Keep M N (stride q) j ∧ Store.Parent N q key d p ∧
      Reply N ka a.search.val (3*q) ∧ Reply N kb b.search.val (4*q) := by
  have la := length_le ka a.d
  have lb := length_le kb b.d
  have lp := length_le key d
  have hlen : (pack key d ++ children a ka b kb).length ≤ 6*q := by
    simp only [children,List.length_append]; omega
  have hj := hs.above
  have h₀ : 14*q ≤ j := hj
  let left := j+8*q+(pack key d).length
  let right := left+(pack ka a.d).length
  have tl : left+(pack ka a.d).length ≤ j+stride q := by unfold left stride; omega
  have tr : right+(pack kb b.d).length ≤ j+stride q := by unfold right left stride; omega
  have ls : j+8*q ≤ left := Nat.le_add_right _ _
  have rs : j+8*q ≤ right := ls.trans (Nat.le_add_right _ _)
  have split := Block.holdsList_append_iff.mp (Block.holdsList_append_iff.mp hg.records).2
  have ga : GraphAt M ka a.d left := split.1
  have gb : GraphAt M kb b.d right := split.2
  obtain ⟨U,pa,wu,xa,fa⟩ := visit (z := j+3*q) hs wa ha (va.trans hv) hm ga ls tl
    (by omega) (by omega)
  have hU : Keep M U (j+8*q) (j+stride q) :=
    fun _ h1 h2 => fa _ (by omega) h2 (by omega)
  have gb' : GraphAt U kb b.d right := Block.HoldsList.frame gb (hU.sub rs tr)
  obtain ⟨T,pb,wt,xb,fb⟩ := visit (z := 4*q) hs wb hb (vb.trans hv) wu gb' rs tr
    (by omega) (by omega)
  have hT : Keep U T (stride q) (j+stride q) :=
    fun _ h1 h2 => fb _ h1 h2 (by unfold stride at h1; omega)
  have ga' : GraphAt T ka a.d left :=
    Block.HoldsList.frame ga ((hU.trans (hT.sub (by omega) le_rfl)).sub ls tl)
  have xa' := xa.frame ha.lt (hT.sub (by omega) (by unfold stride; omega))
  obtain ⟨S,c,m,hc,hf,hr⟩ := hs.answer (t := 3*q) a.hd ha ga' ls tl (by omega)
    (by omega) (by omega) xa'
  have hS : Keep T S (stride q) (j+stride q) := hf.keep (.inr (by unfold stride; omega))
  have hu : Snapshot q j U key d p (children a ka b kb) := by
    refine hg.survives hn.lt hlen ?_
    intro u hz
    exact fa u (by omega) (by unfold stride at *; omega) (by omega)
  have h := (hu.frame hn.lt hlen ((hT.trans hS).sub hj le_rfl)).small
  obtain ⟨N,back,restored⟩ := h.transfer (j := 0) hd hn hv (by simp only [List.append_nil]; omega)
    (.inr (by omega)) hs.room (by rw [Nat.zero_add]; exact hs.enough)
  have mid : Keep S N (3*q) (8*q) := by simpa only [Nat.zero_add] using back.middle
  refine ⟨N,?_,back.run.fits hs.one (m.fits hs.one wt),?_,restored.active hn.lt,
    hr.frame ha.lt (mid.sub le_rfl (by omega)),?_⟩
  · have path := pa.seq ((Path.right U).seq (pb.seq (Path.move (m.seq back.run))))
    simp only [List.append_nil,List.cons_append,List.nil_append] at path
    refine path.mono ?_
    simp only [price]
    unfold Indexed.Data.vol at *
    omega
  · intro z l r
    have he := back.frame z (.inr (by omega))
    exact he.trans (((hT.trans hS) z l (by omega)).trans (fa z l (by omega) (by omega)))
  · exact xb.frame hb.lt fun u l r => (mid u (by omega) (by omega)).trans (hf u (by omega))

end
end DFVS.Flat.Slots

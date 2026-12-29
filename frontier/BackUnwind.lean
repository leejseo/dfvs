import BackWalk

/-! # Running through a prefix of the restoration archive -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (other flag Frames bank unwind trials)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q k h len i j pc t n K : ℕ} {key : V → ℕ} {v : V} {x y z : Data R}
    {M N T A : Mem} {X : Mask V} {Q : Code R} {F : Frames V}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem unwindLoop (p : Loop Q pc) (hn : Keys.Names key q) (hq : 0 < q)
    (bound : 2*j+1 ≤ K)
    (a : Restoration.Ascent q key j i F M N t)
    (c : Cursor x q k n len j (i+F.length) 0)
    (hl : i+F.length ≤ q) (uf : Uniform n F)
    (mem : x.mem = pair (width q) M A) (ha : Words (width q) A)
    (init : x.regs 47 = 1) (u : x.regs 51 = K) :
    ∃ z B m, Trace key q Q (startAt pc) K ⟨pc,x⟩ ⟨resumed pc (unwind j F).1,z⟩ m ∧
      z.mem = pair (width q) N B ∧ Words (width q) B ∧
      Result q k n len j i (Restoration.bank q F) K (unwind j F).1 z ∧ m ≤ 12*t := by
  induction a with
  | nil =>
    exact ⟨x,A,0,.code (.refl _),mem,ha,⟨c.toInfo,c.trial,u,init,fun _ => c⟩,by omega⟩
  | @skip M N i t F g v _ fail ih =>
    have eq : (unwind j ((g,v)::F)).1 = none := by simp [unwind,fail]
    rw [List.length_cons,show i+(F.length+1) = i+1+F.length by omega] at c hl
    obtain ⟨z,B,m,r,e,b,s,le⟩ := ih c hl (fun p l => uf p (List.mem_cons_of_mem _ l)) mem
    rw [fail] at r s
    rw [eq]
    exact ⟨_,_,_,r,e,b,⟨s.info,s.trial,s.globalK,s.reply,by simp⟩,by omega⟩
  | @use M T N i t dly F g v X tail ok ap ih =>
    have eq : (unwind j ((g,v)::F)).1 = (Restoration.insert g X v j).1 := by simp [unwind,ok]
    rw [List.length_cons,show i+(F.length+1) = i+1+F.length by omega] at c hl
    obtain ⟨z,B,m,r,e,b,s,le⟩ := ih c hl (fun p l => uf p (List.mem_cons_of_mem _ l)) mem
    rw [ok] at r s
    have verts : g.vs.length = n := uf (g,v) List.mem_cons_self
    subst n
    obtain ⟨y,dn,h,m₁,u₁⟩ := backward p (s.cursor rfl) (by omega)
    obtain ⟨w,C,l,step,em,bw,f,bit,fee⟩ := applyFrame p.exec h (m₁.trans e) b hn (by omega)
      (Restoration.bank_range q F) (u₁.trans s.globalK) (credit tail ok ap.site.valid v bound) ap
    obtain ⟨u,o,last,me,good,lo⟩ := restart p (h.frame f) hq bit
      ((f _ (by decide)).trans (u₁.trans s.globalK))
    rw [eq]
    exact ⟨_,_,_,.seq r (.seq (.code dn) (.seq step (.code last))),
      me.trans em,bw,good,by omega⟩

end DFVS.Flat.Back

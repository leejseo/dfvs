import RecDispatch

/-! # Return through the stored frame or exit at the root -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment At Fixed)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride Reply)
open LinkFlow (Keeps)
open Indexed (Mask Division)
open Indexed.RecControl (Answer)
open Induce (childKey)

variable {Q : Program .standard 48} {pc w a b u t q j f k : ℕ} {worker : Segment 48}
  {y z : Data 48} {i r : Fin 48} {V : Type} {key : V → ℕ} {d : Indexed.Data V}
  {x : Answer V} {p : Division V}


theorem test_return (h : Sites Q pc worker) (s : Control y q j f) (hq : 0 < q) :
    Runs (width q) Q ⟨pc+8109,y⟩ ⟨pc+8111,y.set 0 (stride q)⟩ 2 := by
  have hi := Pivot.room hq
  have lt := Pivot.low hq
  refine .head _ _ _ _ (set h.ret.cons.1 (hi.of_le (by omega))) (.single ?_)
  refine step_op (s := ⟨pc+8110,y.set 0 14⟩) h.ret.cons.2.cons.1 ?_
  change Data.put (width q) (y.set 0 14) 0 (14*y.regs 27) = _
  rw [s.volume,Data.put_of_fits (hi.of_le (by omega))]
  simp [Data.set,stride]

theorem finish (h : Sites Q pc worker) (s : Returned q (stride q) f key x y) (hq : 0 < q) :
    Runs (width q) Q ⟨pc+8109,y⟩ ⟨pc+(controller worker).size,y.set 0 (stride q)⟩ 3 ∧
      Returned q (stride q) f key x (y.set 0 (stride q)) := by
  have e : (y.set 0 (stride q)).regs 30 = (y.set 0 (stride q)).regs 0 := s.start
  have run := (test_return h s.toControl hq).trans (.single (yes h.ret.cons.2.cons.2.single e))
  refine ⟨?_,control0 s.toControl _,s.words,s.flag,s.result⟩
  change Runs _ _ _ ⟨pc+(8600+worker.size+1),_⟩ _
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact run

theorem openFrame (h : Sites Q pc worker) (c : Context q j f k key d p)
    (s : Control y q (j+stride q) (f-1)) (hd : Header q j d k p t a b y.mem) :
    ∃ z, Runs (width q) Q ⟨pc+8109,y⟩ ⟨pc+8143,z⟩ 34 ∧
      Frame z d q j f k p ∧ z.mem = y.mem ∧ z.regs 41 = y.regs 41 ∧
      z.regs 42 = t ∧ z.regs 38 = a ∧ z.regs 39 = b ∧ z.regs 1 = 1 := by
  have ne : (y.set 0 (stride q)).regs 30 ≠ (y.set 0 (stride q)).regs 0 := by
    change y.regs 30 ≠ stride q
    have lo := c.space.above
    have := c.size
    rw [s.start]
    unfold stride at *
    omega
  obtain ⟨z,go,out,mem,flag,stage,left,right,one⟩ :=
    ascend (control0 s (stride q)) c.space c.size c.pos c.fits hd
  have run := (test_return h s c.space.pos).trans
    (.head _ _ _ _ (no h.ret.cons.2.cons.2.single ne) (placed go h.up))
  exact ⟨z,run,out,mem,flag,stage,left,right,one⟩

variable [Fintype V] {l : Answer ↥(Indexed.read p.A)}

theorem right (h : Sites Q pc worker) (c : Context q j f k key d p)
    (s : Returned q (j+stride q) (f-1) (childKey key p.A) l y)
    (ha : Waiting q j k 0 0 (j+10*q) key d p p.A y.mem) :
    ∃ z t, Runs (width q) Q ⟨pc+8109,y⟩ ⟨pc,z⟩ t ∧ t ≤ 136+75*d.vol ∧
      Entry q (j+stride q) (f-1) p.budget (childKey key p.B) (d.induce p.B).val z ∧
      Joined q j k key d p l z.mem ∧ Keep y.mem z.mem (stride q) j := by
  obtain ⟨v,pop,fm,mem,flag,stage,_,n,_⟩ := openFrame h c s.toControl ha.header
  have eq := stage.trans fm.zero.symm
  obtain ⟨z,_,run,le,out,saved,kept⟩ := next_run c fm (mem.symm ▸ s.words) (mem.symm ▸ ha)
    n (flag.trans s.flag) (mem.symm ▸ s.result)
  rw [mem] at kept
  exact ⟨z,_,pop.trans (.head _ _ _ _ (yes h.route.cons.1 eq)
    ((placed run h.right).trans (.single (jmp h.back.single)))),by omega,out,saved,kept⟩

end DFVS.Flat.RecRAM

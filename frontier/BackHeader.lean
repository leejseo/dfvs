import BackSeed

/-! # Writing the arc endpoint in the header cell -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Layout Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (base)
variable {V : Type} {d : Indexed.Data V} {q k n m len pc K : ℕ}
    {key : V → ℕ} {x y z : Data R} {M N T A : Mem} {W : Mask V} {L : List V}

def write : Segment R := ⟨1,fun _ => [.op (.store 24 47)],fun _ => rfl⟩

theorem write_good : write.Good := by
  intro pc
  simp [write,Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth]

theorem header (s : Setup x q k d.vs.length d.es.length len K)
    (mem : x.mem = pair (width q) M A) (hm : Words (width q) M) (hv : d.vol ≤ q)
    (a : Restoration.Head (width q) M N (base q) (base q+1+2*d.es.length))
    (last : x.regs 47 = base q+1+2*d.es.length) :
    ∃ y, write.RunsTo (width q+1) x y 1 ∧
      y.mem = pair (width q) N A ∧ Setup y q k d.vs.length d.es.length len K ∧
      Words (width q) N := by
  let y : Data R := ⟨x.regs,pair (width q) N A⟩
  have room := arcRoom hv
  have e : Function.update x.mem (x.regs 24) (x.regs 47) = y.mem := by
    rw [s.base,last,mem]
    funext i
    by_cases h : i = base q
    · subst i
      change Function.update (pair (width q) M A) (base q) (base q+1+2*d.es.length) (base q) = pair (width q) N A (base q)
      rw [Function.update_self,WorkMemory.low (room.of_le (by omega)),a.write]
    rw [Function.update_of_ne h]
    change pair _ M A i = pair _ N A i
    simp only [pair,a.frame i h]
  refine ⟨y,?_,rfl,s.frame (fun _ _ _ => rfl),?_⟩
  · intro Q pc pos
    refine .single (step_op (s:=⟨pc,x⟩) (o:=.store 24 47) pos.single ?_)
    change some (Data.mk x.regs (Function.update x.mem (x.regs 24) (x.regs 47))) = some y
    rw [e]
  · intro i
    by_cases h : i = base q
    · rw [h,a.write]; exact room
    rw [a.frame _ h]; exact hm _

def startArchive := seed.seq write

theorem archive_good : startArchive.Good := seed_good.seq write_good

end DFVS.Flat.Back

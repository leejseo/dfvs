import WalkPaintCall
import WalkAscend

/-! # A complete color table at an internal interval -/
namespace DFVS.Flat.WalkISA.PaintLoop
open Cslib.WordRAM
open Link (Arg Segment)
open TicketPatch (R localWidth joint)
open Induce (Mem)
open Indexed (Mask)
open Slots (width Words)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W X : Mask V} {q K h b c : ℕ}
  {M N T D : Mem} {y z : Data R} {G : Segment R}

variable {p : Profile h b} {u : p.Ticket} {x : Data R} {n m : ℕ}

variable {s r i j a : ℕ} {f : Fin s → Fin r}

set_option maxHeartbeats 800000 in
theorem execute (live : Live q K T M D d p u y)
    (hi : i < (RamTicket.prepare p).val.L) (ha : a ∈ starts p.H p.r (i+1))
    (lev : y.regs 288 = i) (cur : y.regs 289 = stop p.H p.r (i+1) a)
    (flag : y.regs 290 = 0) (first : y.regs 291 = a)
    (ptr : y.regs 293 = TicketQuery.splitAddr p (y.regs 67) i a)
    (size : y.regs 294 = p.sizeAt i a)
    (e : Steps q h b d M N (paint (row (RamTicket.prepare p).val u hi ha)) n) :
    ∃ z t, program.RunsTo (localWidth q K+2) y z t ∧ t ≤ 1500*(weight h (i+1)+n) ∧
      Live q K T N D d p u z ∧ Safe y z ∧
      Ascend.Holds z (.direct i (stop p.H p.r (i+1) a)) := by
  let node := row (RamTicket.prepare p).val u hi ha
  obtain ⟨P,n₀,n₁,v,w,rfl⟩ := Steps.parts (A:=colors node.label node.size) (B:=[color node]) e
  obtain ⟨x,r,f,idx,one,k⟩ := init live
  have kp : x.regs 293 = TicketQuery.splitAddr p (x.regs 67) i a := by
    rw [k 293 (by decide) (by decide),k 67 (by decide) (by decide),ptr]
  have l : Labels q K node.label x := labels f hi ha kp
    ((k 294 (by decide) (by decide)).trans size) one
  obtain ⟨z,m,g,b,v',a',eq⟩ := rounds f l idx le_rfl v
  have keep (j : Fin R) (hj : 288 ≤ j.val ∧ j.val ≤ 291) : z.regs j = y.regs j :=
    (a' j (.inr (by omega))).trans (k j (by omega) (by omega))
  have sz : z.regs 294 = node.size := (a' 294 (.inr (by decide))).trans l.size
  have test : done.Holds z := eq.trans sz.symm
  obtain ⟨z',t,tg,tl,v'',o⟩ := send v' node ((keep 288 (by decide)).trans lev)
    ((keep 291 (by decide)).trans first) sz w.single
  have fin (j : Fin R) (hj : 288 ≤ j.val ∧ j.val ≤ 291) : z'.regs j = y.regs j :=
    (o j (.inr (by omega))).trans (keep j hj)
  refine ⟨z',_,(r.seq (g.done test)).seq tg,?_,v'',?_,(fin 288 (by decide)).trans lev,
    (fin 289 (by decide)).trans cur,(fin 290 (by decide)).trans flag⟩
  · have := node.fields.2.2.2
    have : h+1 ≤ (i+1+1)*(h+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    unfold weight
    omega
  · exact Safe.trans (fun j hj => k j (by omega) (by omega)) (a'.safe.trans o.safe)

end DFVS.Flat.WalkISA.PaintLoop

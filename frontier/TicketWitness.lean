import TicketService

/-! # Threading extra graph certificates along the computed schedule -/
namespace DFVS.Flat.TicketPatch
open Cslib.WordRAM Link
open Induce (Mem)
open Indexed (Mask)
open Slots (width Words Reply)
open WorkMemory (pair)
open TicketSearch (Attempt Ready)

variable {V : Type} [Fintype V] [DecidableEq V] {q K h b pc : ℕ} {T B C D : Mem}
    {F : Reg} {v : Data 48} {y : Data R} {A : Segment R} {Q : Code}
    {H : Indexed.Data V} {W : Mask V} {key : V → ℕ}

/-- A graph verifier is allowed to return any memory satisfying both
the checked trial and the additional witness. -/
def Supplies (q : ℕ) (key : V → ℕ) (H : Indexed.Data V) (W : Mask V) (P : Witness h b) :=
  ∀ (r : Branch h b) (M : Mem), Ready q key H W M →
    ∃ N, Attempt q key H W r M N ∧ P r M N

theorem loop {P : Witness h b} (work : Supplies q key H W P)
    (L : List (Branch h b)) (hm : Ready q key H W B) (a : Option (Mask V)) (ha : Reply B key a 0) :
    ∃ C, TicketLoop.Chain (Strong key q H W P) (B,a) L
        (C,L.foldl (fun z r => (H.visit W z r).val) a) ∧
      TicketSearch.Trace q key H W B C a L (TicketSearch.bill H W a L) ∧
      Ready q key H W C ∧ Reply C key (L.foldl (fun z r => (H.visit W z r).val) a) 0 := by
  induction L generalizing B a with
  | nil => exact ⟨B,.nil,.done ..,hm,ha⟩
  | cons r L ih =>
    rw [TicketSearch.bill,List.foldl_cons]
    cases a with
    | some X =>
      obtain ⟨C,chain,t,out,last⟩ := ih hm (some X) ha
      exact ⟨C,.cons ⟨.skip,fun e => by cases e⟩ chain,.skip t,out,last⟩
    | none =>
      obtain ⟨M,test,aux⟩ := work r B hm
      obtain ⟨C,chain,t,out,last⟩ := ih test.ready _ test.result
      exact ⟨C,.cons ⟨.test test,fun _ => aux⟩ chain,.test test t,out,last⟩

variable {P : Witness (H.card W).val b}

theorem scheduled (work : Supplies q key H W P) (hm : Ready q key H W B) :
    ∃ C, TicketLoop.Chain (Strong key q H W P) (B,none)
        (RamTicket.schedule (H.card W).val b) (C,(H.disjoint W b).val) ∧
      TicketSearch.Computed q key H W b B C := by
  obtain ⟨C,ch,tr,ready,reply⟩ := loop work (RamTicket.schedule (H.card W).val b) hm none
    (by intro _ e; cases e)
  simp only [Indexed.Data.disjoint,Indexed.Code.val_bind,RamTicket.program_val]
  refine ⟨C,ch,tr,ready,?_⟩
  simp only [Indexed.Data.disjoint,Indexed.Code.val_bind,RamTicket.program_val]
  exact reply

theorem verified (args : LinkTrial.Request v H q (H.card W).val b)
    (low : v.mem = pair (width q) T B) (work : Supplies q key H W P) (hm : Ready q key H W B)
    (hk : (H.card W).val+b ≤ K) (regK : y.regs 64 = K)
    (p : projects y v) (mem : y.mem = pair (localWidth q K+1) v.mem D)
    (hd : Words (localWidth q K) D) (here : At Q pc ((block A).code pc)) :
    ∃ C, LinkTrial.Service q key H W b T B C v ∧
      Verified (localWidth q K+2) (localWidth q K) q K b key H W T C v y Q pc A P := by
  obtain ⟨C,ch,done⟩ := scheduled work hm
  refine ⟨C,⟨low,args,done,TicketMachine.search done⟩,
    complete args low ch ?_ ?_ regK p mem hd here⟩
  · exact (space q K (localWidth q K)).trans (by
      unfold bits
      exact Nat.pow_le_pow_right Nat.two_pos (by omega))
  · unfold localWidth TicketLoop.width RamTicket.wordBits; omega

end DFVS.Flat.TicketPatch

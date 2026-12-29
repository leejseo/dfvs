import LinkService

/-! # A linked trial at every occurrence of a guess -/
namespace DFVS.Flat.LinkTrial
open Cslib.WordRAM
open Slots (width Words BankAt)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask diff)
open GuessGuard (status)
variable {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V}
    {q i g j : ℕ} {key : V → ℕ} {W I : Mask V} {M N A : Mem} {y : Data 48}

structure Checked (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W : Mask V) (g j : ℕ) (I : Mask V) : Prop extends GuessWork.Tested q M N key d W g j I where
  linked : ∀ {i y A}, WorkTransfer.Source q i M key d → Header y d q i g j →
    y.mem = pair (width q) M A → Words (width q) A → Stage q key d W I j y N A

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : WorkTransfer.Source q i M key d)
    (hx : BankAt M key I 0) (hw : BankAt M key W g)
    (lo : q ≤ g) (hi : g+q ≤ 3*q) (hj : j ≤ q) :
    ∃ N, Checked q M N key d W g j I := by
  obtain ⟨N,e⟩ := GuessWork.execute hd hn hv hm hg hx hw lo hi hj
  refine ⟨N,e,?_⟩
  intro a y A graph head mem ha
  obtain ⟨T,p,rfl⟩ := e.saved
  have fr := p.frame hn
  have source := graph.frame (N:=T) (fun z h => fr z (.inr (by omega)))
  have xt := hx.frame hn.lt (fr.keep (.inl (by omega)))
  exact stage hd head mem hm ha hv source.limit hi hj p
    (GuessWork.resume hd hn hv p.fits source xt p.out hj)

theorem measured (d : Indexed.Data V) (W I : Mask V) (j : ℕ) :
    GuessWork.charge d W j I = allowance d W I j +
      if status d W j I = 0 ∨ status d W j I = 1 then 0 else
        TicketMachine.charge (d.isolate I).val (diff W I) (j-(d.card I).val) := by
  unfold GuessWork.charge GuessWork.after allowance ticks
  split_ifs <;> omega

end DFVS.Flat.LinkTrial

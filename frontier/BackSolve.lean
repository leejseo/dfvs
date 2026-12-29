import BackArchive
import BackAPI

/-! # From the merged mask to the restoration reply -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Segment At)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)

def program := prepare.seq reverseSearch

def ticketPC := passSite prepare.size

theorem fixed : program.Good := prepare_good.seq search_good

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem restore : Solves program ticketPC := by
  refine ⟨fixed,?_⟩
  intro V _ _ d W q k K M N A key s hk e input mem words
  obtain ⟨U,T,B,D,cl,ex,ht,ar,_,_,wd,tr,_,out⟩ := e.trace
  obtain ⟨x,m,r,f,setup,l⟩ := prepared input mem e.words e.volume cl ex ht ar
  have init := setup.toInfo
  have frame : Info x q k d.vs.length (Isolate.frames d (d.list W).val).length := by
    rwa [Isolate.frames_length]
  have place := Segment.split (A:=prepare) (B:=reverseSearch) (At.whole (program.code 0))
  obtain ⟨z,C,n,run,hz,wc,b,le⟩ := search place.2 e.names e.volume e.budget hk tr frame
    setup.trial e.size (uniform d _) setup.globalK f words wd out
  have start := r place.1
  rw [Nat.zero_add] at start run
  refine ⟨z,C,m+n,?_,hz,wc,?_,?_⟩
  · exact .seq (.code start) run
  · rw [← Restoration.result_eq]
    exact b
  · unfold fixedCost at l
    unfold Budgets.charge Restoration.charge
    unfold Restoration.deliverTime at le
    omega

end DFVS.Flat.Back

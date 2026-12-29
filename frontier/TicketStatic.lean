import TicketTotal

/-! # The linked enumerator uses the deterministic standard basis without reading the width -/
namespace DFVS.Flat.TicketMachine
open Cslib.WordRAM

private def ordinary (f : Relocate.Cmd TicketCore.R) : Bool :=
  decide (f.IsRandFree ∧ ¬ f.ReadsWidth)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem checked : program.all ordinary = true := by decide

theorem fixed : program.length = 555 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  have h := List.all_eq_true.mp checked
  refine ⟨length, fun f hf => ?_, ?_⟩
  · exact (of_decide_eq_true (h f hf)).1
  rintro ⟨f,hf,hw⟩
  exact (of_decide_eq_true (h f hf)).2 hw

end DFVS.Flat.TicketMachine

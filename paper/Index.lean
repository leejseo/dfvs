import DFVS
import Lean

/-! Emit the declarations known to Lean, including private names. -/
open Lean Elab Command

run_cmd liftCoreM do
  let header := (← getEnv).header
  for mod in header.moduleNames, data in header.moduleData do
    if (`DFVS).isPrefixOf mod then
      for name in data.constNames do
        let user := privateToUserName name
        let loc := (← findDeclarationRanges? name).map (fun r => (r.selectionRange.pos.line, r.range.endPos.line))
        let (line, last) := loc.getD (0,0)
        IO.println s!"{mod}\t{user}\t{line}\t{last}\t{name}"

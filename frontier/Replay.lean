import LeanChecker

/-!
Replay exactly the modules that the build produced. LeanChecker's CLI
searches the entire Lean path once per prefix. Both manifests here give
full names, so we can invoke its per-module check directly.
-/

#eval show IO Unit from do
  let some upstream ← IO.getEnv "DFVS_REPLAY_UPSTREAM"
    | throw (IO.userError "Run this check through frontier/env.sh")
  let localNames ← IO.FS.lines "frontier/modules.txt"
  let modules := (upstream.splitOn " ").toArray ++ localNames
  if localNames.isEmpty || upstream.isEmpty || modules.toList.eraseDups.length != modules.size then
    throw (IO.userError "Empty or duplicate replay manifest")
  let jobs ← modules.mapM fun name =>
    IO.asTask do
      try
        replayFromImports name.toName
      catch e =>
        throw (IO.userError s!"Replay failed in {name}\n{e}")
  for job in jobs, name in modules do
    IO.ofExcept job.get
    IO.println s!"replaying {name}"

import Lake
import Lake.Build.Module
import Lake.Load.Workspace

open Lake System
namespace CnLawTools.HeaderCache

/-- Private CLI trial. Only the executable in this in-memory workspace changes.
Lake still schedules its own elabArts jobs and owns output hashes and traces. -/
def build (args : List String) : IO Unit := do
  let [shim,manifest,mode] := args | throw <| IO.userError "missing compiler launcher"
  let files ← IO.FS.lines manifest
  if files.isEmpty then throw <| IO.userError "no static targets"
  unless mode == "--ab" || mode == "--group" do throw <| IO.userError "unknown mode"
  if mode == "--ab" && files.size != 3 then throw <| IO.userError "exactly three smoke targets required"
  let (elan, some lean, some lake) ← findInstall?
    | throw <| IO.userError "installation unavailable"
  let prior ← (Lake.Env.compute lake lean elan).toIO IO.userError
  let base ← IO.currentDir
  let some ws ← (loadWorkspace {
      lakeEnv := prior, wsDir := base, relConfigFile := "lakefile.toml",
      updateDeps := false, updateToolchain := false }).toBaseIO
    | throw <| IO.userError "cannot resolve workspace"
  let ws := { ws with lakeEnv := { ws.lakeEnv with
    lean := { ws.lakeEnv.lean with lean := (shim : FilePath) },
    noCache := if mode == "--ab" then true else ws.lakeEnv.noCache,
    enableArtifactCache? := if mode == "--ab" then some false else ws.lakeEnv.enableArtifactCache? } }
  let mods ← files.mapM fun (path : String) => do
    let canonical ← IO.FS.realPath (path : FilePath)
    let some mod := ws.findModuleBySrc? canonical
      | throw <| IO.userError s!"unknown Lake module {path}"
    unless (← IO.FS.realPath mod.leanFile) == canonical do
      throw <| IO.userError s!"path mismatch {path}"
    pure mod
  -- Smoke only: exact root modules and official Lake's own cleanup API.
  -- No source edit and no package/output cache deletion beyond these targets.
  if mode == "--ab" then
    let canonicalBase ← IO.FS.realPath base
    let expectedBuild ← IO.FS.realPath (base / ".lake" / "build")
    unless expectedBuild == canonicalBase / ".lake" / "build" do
      throw <| IO.userError "noncanonical build directory"
    for mod in mods do
      unless (← IO.FS.realPath mod.pkg.dir) == canonicalBase &&
          (← IO.FS.realPath mod.pkg.buildDir) == expectedBuild &&
          mod.pkg.enableArtifactCache? != some true do
        throw <| IO.userError "not a root-package smoke target"
      for parent in [mod.leanLibDir, mod.irDir] do
        if ← parent.pathExists then
          unless (← IO.FS.realPath parent) == parent.normalize do
            throw <| IO.userError "noncanonical module output parent"
    for mod in mods do
      mod.clearOutputArtifacts
      mod.clearOutputHashes
      removeFileIfExists mod.traceFile
      IO.println s!"Cold smoke target {mod.name}"
  ws.runBuild do
    let jobs ← mods.mapM fun mod => mod.elabArts.fetch
    pure (Job.mixArray jobs)

end CnLawTools.HeaderCache

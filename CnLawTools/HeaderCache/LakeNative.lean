import Lake
import Lake.Build.Module
import Lake.Load.Workspace

open Lake System
namespace CnLawTools.HeaderCache

/-- Check a configured output parent against the independently constructed
standard path below the canonical build root. A missing parent is safe only
when its nearest existing ancestor has the corresponding canonical identity. -/
private partial def verifyOutputParent (actual expected : FilePath) : IO Unit := do
  if ← actual.pathExists then
    let resolved ← IO.FS.realPath actual
    unless resolved.normalize == expected.normalize do
      throw <| IO.userError s!"noncanonical module output parent: {actual}; resolved {resolved}; expected {expected}"
  else
    unless actual.fileName == expected.fileName do
      throw <| IO.userError s!"unexpected missing output component: {actual}; expected {expected}"
    let some a := actual.parent | throw <| IO.userError s!"missing output ancestor: {actual}"
    let some e := expected.parent | throw <| IO.userError s!"missing expected output ancestor: {expected}"
    if a == actual || e == expected then
      throw <| IO.userError "noncanonical output ancestor cycle"
    verifyOutputParent a e

/-- Serialize actual Lake module paths from the existing workspace.
Names are never used to guess a package source or compiler artifact. -/
private def closureModuleRow (mod : Module) : IO Lean.Json := do
  let source ← IO.FS.realPath mod.leanFile
  let packageRoot ← IO.FS.realPath mod.pkg.dir
  return Lean.Json.mkObj [("name", Lean.toJson mod.name.toString),
    ("source", Lean.toJson source.toString), ("packageRoot", Lean.toJson packageRoot.toString),
    ("olean", Lean.toJson mod.oleanFile.toString)]

/-- Same existing Lake recursive import jobs as the normal build; no new
parser or second source graph. Called before any actual author jobs fetch. -/
private def writeSourceClosure (roots : Array Module) (candidate : String)
    (out : FilePath) : FetchM Unit := do
  let mut rootRows : List (String × Lean.Json) := []
  let mut modules : Array Lean.Json := #[]
  let mut seen : Std.HashMap Lean.Name Module := {}
  for mod in roots do
    let imported ← (← mod.transImports.fetch).await
    rootRows := (mod.name.toString, Lean.toJson (imported.map (·.name.toString))) :: rootRows
    for dependency in #[mod] ++ imported do
      if let some existing := seen[dependency.name]? then
        unless existing.leanFile == dependency.leanFile &&
            existing.pkg.dir == dependency.pkg.dir &&
            existing.oleanFile == dependency.oleanFile do
          error s!"ambiguous Lake module {dependency.name}"
      else
        seen := seen.insert dependency.name dependency
        modules := modules.push (← closureModuleRow dependency)
  if ← out.pathExists then error "existing source closure receipt"
  IO.FS.writeFile out (Lean.Json.mkObj [
    ("candidate",Lean.toJson candidate),("roots",Lean.Json.mkObj rootRows),
    ("modules",Lean.Json.arr modules)]).compress

/-- Private CLI trial. Only the executable in this in-memory workspace changes.
Lake still schedules its own elabArts jobs and owns output hashes and traces. -/
def build (args : List String) : IO Unit := do
  let [shim,manifest,mode] := args | throw <| IO.userError "missing compiler launcher"
  let files ← IO.FS.lines manifest
  if files.isEmpty then throw <| IO.userError "no static targets"
  if files.toList.eraseDups.length != files.size then
    throw <| IO.userError "duplicate static targets"
  unless mode == "--ab" || mode == "--group" || mode == "--cold" do throw <| IO.userError "unknown mode"
  if mode == "--ab" && files.size != 3 then throw <| IO.userError "exactly three smoke targets required"
  -- This executable lives in the workspace, not beside the toolchain's
  -- `lean` binary. Use the actual pinned Lean installation supplied by
  -- `lake env`; standalone Lake-install discovery assumes a build tree.
  let elan ← findElanInstall?
  let some lean ← findLeanInstall?
    | throw <| IO.userError "Lean toolchain unavailable"
  -- The detector's sealed compiler must also be the original compiler
  -- independently selected by this actual Lake workspace. Check before
  -- replacing it with the private adapter; no stale toolchain fallback.
  let some job ← IO.getEnv "STATIC_JOB"
    | throw <| IO.userError "missing private compiler policy"
  let .ok policy := Lean.Json.parse (← IO.FS.readFile (FilePath.mk job / "policy.json"))
    | throw <| IO.userError "invalid private compiler policy"
  let .ok expected := policy.getObjValAs? String "lean"
    | throw <| IO.userError "missing detected compiler path"
  let expected ← IO.FS.realPath expected
  unless (← IO.FS.realPath lean.lean) == expected do
    throw <| IO.userError "detected compiler differs from Lake installation"
  let lake := LakeInstall.ofLean lean
  unless ← lake.lake.pathExists do throw <| IO.userError "Lake toolchain unavailable"
  let prior ← (Lake.Env.compute lake lean elan).toIO IO.userError
  let base ← IO.currentDir
  let some ws ← (loadWorkspace {
      lakeEnv := prior, wsDir := base, relConfigFile := "lakefile.toml",
      updateDeps := false, updateToolchain := false }).toBaseIO
    | throw <| IO.userError "cannot resolve workspace"
  unless (← IO.FS.realPath ws.lakeEnv.lean.lean) == expected do
    throw <| IO.userError "detected compiler differs from Lake workspace"
  let ws := { ws with lakeEnv := { ws.lakeEnv with
    lean := { ws.lakeEnv.lean with lean := (shim : FilePath) },
    noCache := if mode != "--group" then true else ws.lakeEnv.noCache,
    enableArtifactCache? := if mode != "--group" then some false else ws.lakeEnv.enableArtifactCache? } }
  let mods ← files.mapM fun (path : String) => do
    -- The reviewed manifest contains canonical project-relative module paths.
    -- Lake's path resolver compares the source-directory spelling lexically;
    -- Windows canonical real paths can have a different spelling. Resolve the
    -- exact module Name by the same official lookup as `lake build +Module`,
    -- then authenticate the actual source path independently below.
    let relative : FilePath := path
    let components := relative.components
    if relative.isAbsolute || relative.extension != some "lean" ||
        components.any (fun part => part.isEmpty || part == "." || part == "..") then
      throw <| IO.userError s!"invalid relative module path {path}"
    let moduleName := (relative.withExtension "").components.foldl Lean.Name.str Lean.Name.anonymous
    let canonical ← IO.FS.realPath relative
    let some mod := ws.findTargetModule? moduleName
      | throw <| IO.userError s!"unknown Lake module {path}"
    unless (← IO.FS.realPath mod.leanFile) == canonical do
      throw <| IO.userError s!"path mismatch {path}"
    pure mod
  -- Both cold modes authenticate exact root modules. Only the three-file
  -- smoke clears outputs; a whole cold roster must already be unbuilt.
  if mode != "--group" then
    let canonicalBase ← IO.FS.realPath base
    let expectedBuild ← IO.FS.realPath (base / ".lake" / "build")
    unless expectedBuild == canonicalBase / ".lake" / "build" do
      throw <| IO.userError "noncanonical build directory"
    for mod in mods do
      unless (← IO.FS.realPath mod.pkg.dir) == canonicalBase &&
          (← IO.FS.realPath mod.pkg.buildDir) == expectedBuild &&
          mod.pkg.enableArtifactCache? != some true do
        throw <| IO.userError "not a root-package smoke target"
      let modulePrefix := mod.name.getPrefix
      let expectedLean := Lean.modToFilePath (expectedBuild / "lib" / "lean") modulePrefix ""
      let expectedIr := Lean.modToFilePath (expectedBuild / "ir") modulePrefix ""
      verifyOutputParent mod.leanLibDir expectedLean
      verifyOutputParent mod.irDir expectedIr
    if mode == "--cold" then
      for mod in mods do
        for output in #[mod.ltarFile, mod.oleanFile, mod.oleanServerFile,
            mod.oleanPrivateFile, mod.ileanFile, mod.irSigFile, mod.irFile,
            mod.cFile, mod.bcFile] do
          if (← output.pathExists) || (← (output.addExtension "hash").pathExists) then
            throw <| IO.userError s!"cold target already built: {mod.name}"
        if (← mod.traceFile.pathExists) || (← mod.setupFile.pathExists) then
          throw <| IO.userError s!"cold target already prepared: {mod.name}"
  if mode == "--ab" then
    for mod in mods do
      mod.clearOutputArtifacts
      mod.clearOutputHashes
      removeFileIfExists mod.traceFile
      IO.println s!"Cold smoke target {mod.name}"
  let shared := (policy.getObjVal? "sharedSourceSeal").toOption
  let closureRoots ← if shared.isSome then do
      unless mode == "--cold" do throw <| IO.userError "shared source seal requires a cold roster"
      let controls := #[`CnLawTools.HeaderCache.Detect,`CnLawTools.HeaderCache.LakeNative,
        `CnLawTools.HeaderCache.ResidentFrontend,`CnLaw.Kernel.Syntax.Source.EditionRegistry]
      let support ← controls.mapM fun name =>
        match ws.findTargetModule? name with
        | some mod => pure mod
        | none => throw <| IO.userError s!"missing source seal control module {name}"
      pure (mods ++ support)
    else pure #[]
  ws.runBuild do
    if let some sealPolicy := shared then
      let .ok candidate := sealPolicy.getObjValAs? String "candidate" |
        error "invalid shared source seal candidate"
      writeSourceClosure closureRoots candidate (FilePath.mk job / "actual-source-closure.json")
    let jobs ← mods.mapM fun mod => mod.elabArts.fetch
    pure (Job.mixArray jobs)

end CnLawTools.HeaderCache

/-- Native opt-in entry; Lake configuration elaboration needs linked interpreter symbols. -/
def main := CnLawTools.HeaderCache.build

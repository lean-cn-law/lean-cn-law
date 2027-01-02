import CnLawNormVerify.ArticleLayers
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Compiler.Input

open Lean Elab Command

/-- A not-yet-loaded import is syntax-neutral only when its actual canonical
source is an edition registry expressed entirely through the already loaded
native registry command. This never evaluates or imports arbitrary project code.
The same proof is shared for every author using that registry. -/
private def syntaxNeutralRegistry (env : Environment) (root : System.FilePath) (mod : Name) :
    IO (Option (List Syntax)) := do
  try
    unless mod.components.all (fun part => match part with
      | .str _ segment => !segment.isEmpty && segment != "." && segment != ".." &&
          !segment.contains '/' && !segment.contains '\\'
      | _ => false) do
      return none
    let file := Lean.modToFilePath root mod "lean"
    unless (← IO.FS.realPath file) == file do return none
    let raw ← IO.FS.readFile file
    let context := Parser.mkInputContext raw file.toString
    let (header, initial, messages) ← Parser.parseHeader context
    if messages.hasErrors || Lean.Elab.HeaderSyntax.isModule header ||
        !(Lean.Elab.HeaderSyntax.imports header).all
          (fun dep => env.header.moduleNames.contains dep.module) then
      return none
    let mut state := initial
    let mut messages := messages
    let mut registries : List Syntax := []
    repeat
      let (command, next, log) := Parser.parseCommand context {env, options := {}} state messages
      messages := log
      if messages.hasErrors then return none
      if command.isOfKind `Lean.Parser.Command.eoi then return if registries.isEmpty then none else some registries
      if Parser.isTerminalCommand command then return none
      state := next
      if command.isOfKind `CnLaw.Edition.editionsCmd && command[0].getAtomVal == "edition_family" then
        registries := command :: registries
      else unless command.isOfKind `Lean.Parser.Command.namespace ||
          command.isOfKind `Lean.Parser.Command.end ||
          command.isOfKind `Lean.Parser.Command.moduleDoc do
        return none
    return none
  catch _ => return none

/-- Only the existing native static-author recognizer and actually loaded
imports determine eligibility. Any other source is audited in the original
legacy parser environment by the host; there is just one AST reader. -/
elab "#articleLayersStatic" : command => do
  let some report ← IO.getEnv "CNLAW_ARTICLE_LAYER_LEGACY_REPORT" |
    throwError "set CNLAW_ARTICLE_LAYER_LEGACY_REPORT for the full audit partition"
  let some rootPath ← IO.getEnv "CNLAW_ARTICLE_LAYER_ROOT" |
    throwError "set CNLAW_ARTICLE_LAYER_ROOT for source dependency checks"
  let root ← IO.FS.realPath rootPath
  let env ← getEnv
  let (paths, includeStyle) ← CnLawNormVerify.articleLayerInputs
  let mut neutral : Std.HashMap Name (Option (List (Option CnLaw.Edition.SourceAliases))) := {}
  let mut fallback : Array String := #[]
  let mut results : List (String × Json) := []
  for path in paths do
    let raw ← IO.FS.readFile path
    let (header, _, _) ← Parser.parseHeader (Parser.mkInputContext raw path)
    let imports := Lean.Elab.HeaderSyntax.imports header
    -- A source with another syntax provider is never silently interpreted in
    -- the light environment merely because its outer command looks static.
    let mut known := true
    let mut registries : List (Option CnLaw.Edition.SourceAliases) := []
    for dep in imports do
      if env.header.moduleNames.contains dep.module then continue
      let valid ← match neutral[dep.module]? with
        | some value => pure value
        | none =>
          match ← liftIO (syntaxNeutralRegistry env root dep.module) with
          | none => pure none
          | some commands => do
            let aliases ← commands.mapM fun registry =>
              try liftMacroM (CnLaw.Edition.sourceAliasesOfSyntax registry)
              catch _ => pure none
            pure (some aliases)
      neutral := neutral.insert dep.module valid
      match valid with
      | none =>
        known := false
        break
      | some commands => registries := registries ++ commands
    if !known then
      fallback := fallback.push path
      continue
    let eligible ← CnLaw.Syntax.Static.Direct.discoverCommand env imports path raw
    if eligible.isNone then
      fallback := fallback.push path
      continue
    -- Exactly one syntax-neutral, actually imported registered domain is
    -- eligible. No source spelling or alternative registry is guessed.
    let aliases := match registries with
      | [some registered] =>
        if Std.TreeMap.isEmpty (CnLaw.Edition.sourceAliasIndex.getState env) then some registered else none
      | _ => none
    let result ← CnLawNormVerify.parseArticleLayers env path includeStyle aliases
    let parseError := match result.getObjValAs? Bool "parseError" with
      | .ok true => true
      | _ => false
    if parseError then
      fallback := fallback.push path
    else
      results := (path, result) :: results
  IO.FS.writeFile report (toJson fallback).compress
  liftIO <| IO.println (Json.mkObj results.reverse).compress

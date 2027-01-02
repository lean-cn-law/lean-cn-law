import CnLawNormVerify.StaticPositions
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Kernel.Syntax.Source.Corpus
import Lean.Meta.Eval

/-! Generator-only metadata. Compiled source identities select an independent
archive; neither authored quotations nor filename conventions supply law text. -/
namespace CnLawNormVerify.CorpusShards
open Lean CnLaw CnLaw.Syntax.Static CnLawNormVerify.StaticPositions
open CnLaw.Syntax.Static.Corpus

private structure FamilyMetadata where
  law : String
  basis : String
  editions : List (Edition.Reference × Nat)

private def familyMetadata {E Time : Type} [DecidableEq E] [Hashable E]
    (family : Edition.Family E) (windows : Edition.PreparedWindowLookup E Time) :
    Option FamilyMetadata := do
  guard (family.instrument == windows.family.instrument &&
    family.registered == windows.family.registered)
  let editions ← family.registered.mapM fun (e, named) => do
    let (ref,window) ← windows.resolve e
    guard (ref == named.reference)
    return (ref,windows.clock.legalDay window.begins)
  return ⟨family.instrument,windows.clock.basis,editions⟩

private structure CorpusPosition where
  edition : String
  article : String
  paragraph : String

private def positionsFor {E : Type} (article : Article E Label Bindings)
    (family : Edition.Family E) : Except Failure (Array CorpusPosition) := do
  let rows ← collect (fun _ _ _ _ => .ok ()) article family
  return rows.map fun row => ⟨row.source.provision.edition,
    row.source.provision.article.key,row.source.provision.paragraph⟩

private def providerReferences {E : Type} (archive : CorpusData E) :
    Option (List Edition.Reference) := do
  let rows ← archive.editions.mapM archive.metadata
  guard (!rows.isEmpty && rows.all (fun (_,label,digest) => !label.isEmpty && !digest.isEmpty))
  let refs := rows.map (·.1)
  guard refs.Nodup
  return refs

private def referenceJson (ref : Edition.Reference) : Json :=
  Json.mkObj [("law",toJson ref.instrument),("edition",toJson ref.key)]

/-- The import catalog is discovered by the ordinary source-file inventory.
Actual canonical article tags, edition family declarations and existing
independent typed archive providers decide which physical sources are needed. -/
unsafe def discover (authors providers : List Name) : MetaM Unit := do
  let env ← getEnv
  let mut provided : List Edition.Reference := []
  for module in providers do
    let archive := module.str "archive"
    let some info := env.find? archive | throwError "Missing corpus provider {archive}"
    unless info.type.isAppOf ``CorpusData do throwError "Invalid corpus provider {archive}"
    let some idx := env.getModuleIdxFor? archive | throwError "Missing provider owner {archive}"
    unless env.header.moduleNames[idx.toNat]! == module do throwError "Foreign corpus provider {archive}"
    let expr ← Meta.mkAppM ``providerReferences #[mkConst archive]
    let some refs ← Meta.evalExpr (Option (List Edition.Reference)) (← Meta.inferType expr) expr |
      throwError "Invalid provider reference roster {archive}"
    provided := provided ++ refs
    IO.println (Json.mkObj [("kind",toJson "provider"),("module",toJson module.toString),
      ("references",toJson (refs.map referenceJson))]).compress
  unless provided.Nodup do throwError "Overlapping independent corpus providers"
  let families ← indexedFamilies env
  let mut cache : NameMap FamilyMetadata := {}
  for module in authors do
    let some idx := env.getModuleIdx? module | throwError "Missing author module {module}"
    let declarations := Lower.StaticRoster.moduleArticles env idx
    unless !declarations.isEmpty do throwError "No actual static article in {module}"
    for decl in declarations do
      unless Lower.StaticRoster.canonicalArticle env decl do throwError "Noncanonical static article {decl}"
      let info ← getConstInfo decl
      let some edition := info.type.getAppArgs[0]? | throwError "Missing article domain {decl}"
      let #[family] := families.getD edition #[] | throwError "Missing or ambiguous edition family {decl}"
      let some owner := env.getModuleIdxFor? family | throwError "Missing family module {family}"
      let metadata ← match cache.find? family with
        | some data => pure data
        | none => do
          let windows := family.getPrefix.str "articlePreparedWindows"
          unless env.getModuleIdxFor? windows == some owner do
            throwError "Missing same-namespace generated window lookup {family}"
          let expr ← Meta.mkAppM ``familyMetadata #[mkConst family,mkConst windows]
          let some data ← Meta.evalExpr (Option FamilyMetadata) (← Meta.inferType expr) expr |
            throwError "Invalid registered effective-time roster {family}"
          cache := cache.insert family data
          pure data
      let covered := metadata.editions.all (fun (ref,_) => provided.contains ref)
      let rows ← if covered then pure #[] else do
        let expr ← Meta.mkAppM ``positionsFor #[mkConst decl,mkConst family]
        let .ok result ← Meta.evalExpr (Except Failure (Array CorpusPosition))
          (← Meta.inferType expr) expr | throwError "Invalid source positions {decl}"
        unless !result.isEmpty do throwError "No active source position {decl}"
        pure result
      IO.println (Json.mkObj [("kind",toJson "author"),("module",toJson module.toString),
        ("declaration",toJson decl.toString),("family",toJson family.toString),
        ("familyModule",toJson env.header.moduleNames[owner.toNat]!.toString),
        ("law",toJson metadata.law),("basis",toJson metadata.basis),
        ("editions",toJson (metadata.editions.map fun (ref,day) =>
          Json.mkObj [("reference",referenceJson ref),("effectiveDay",toJson day)])),
        ("positions",toJson (rows.map fun row => Json.mkObj [("edition",toJson row.edition),
          ("article",toJson row.article),("paragraph",toJson row.paragraph)]))]).compress

end CnLawNormVerify.CorpusShards

import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article117
  retained_from .enacted1982
  source 117
  where
  | S fiscalAutonomy source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "民族自治地方" => model agencyArea := autonomousAreas.place
        | PART "的" .case
      | NOUN "自治机关" => model agency := autonomousComposition.autonomyOrganRole
    | VERB model mode : NKind := .power
      | VERB "有"
      | NOUN .obj
        | S .adjunction .acl
          | VERB "管理" => model manage : ObjectId := ⟨"cn.constitution.art117.manageFinance"⟩
          | NOUN "地方财政" .obj
          | PART "的"
        | NOUN "自治权" => model power : ObjectId := ⟨"cn.constitution.art117.financeAutonomy"⟩
    | PUNCT "。"
  | S revenueUse source "1"
    | NOUN .nsubj condition
      | ADV "凡是" => model all : ScopeQuantifier := .universal
      | S .adjunction .acl condition
        | ADP .adjunction .obl
          | ADP "依照"
          | NOUN "国家财政体制" .obl => model system : ObjectId := ⟨"cn.constitution.art117.fiscalSystem"⟩
        | VERB "属于" => model belongs : ObjectId := ⟨"cn.constitution.art117.revenueBelongs"⟩
        | NOUN "民族自治地方" .obj => model areaTarget := autonomousAreas.place
        | PART "的"
      | NOUN "财政收入" => model revenue : ObjectId := ⟨"cn.constitution.art117.revenue"⟩
    | PUNCT "，"
    | VERB
      | ADV "都" .advmod => model universalConcord := revenueUse.all
      | AUX "应当" .aux => model mode : NKind := .duty
      | ADP .adjunction .obl
        | ADP "由" => model role : ArgumentStructure.ThetaRole := .agent
        | NOUN .obl
          | NOUN .adjunction .nmod
            | NOUN "民族自治地方" => model agencyArea := autonomousAreas.place
            | PART "的" .case
          | NOUN "自治机关" => model agency := autonomousComposition.autonomyOrganRole
      | ADV "自主地" .advmod => model autonomousDetermination : LexicalPredicateModifier := .autonomousDetermination
      | VERB "安排使用" => model allocate : ObjectId := ⟨"cn.constitution.art117.allocateRevenue"⟩ => { explanation := "地方财政收入实际归属是独立条件。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«117-AutonomousFinance»
import CnLaw.Kernel.Syntax.Tree.Predication
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article117] article117).any fun rows => rows.length == 12 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

private def concord117 (e : Edition) : Option Bool := do
  let db ← (registryFor [article117]).toOption
  let selected ← (db.atEdition (article117.key `revenueUse) e).toOption
  let original ← (query selected `revenueUse.all).toOption
  let marker ← (query selected `revenueUse.universalConcord).toOption
  let owner ← marker.cursor.parent?
  let [actual] ← (Cursor.roleMeaningsIn (owner.children.getD []) .advmod
    (fun meaning => meaning == .quantifier .universal)).toOption | none
  let first ← original.cursor.bound.toOption
  return marker.id != original.id && actual.1.id == marker.id &&
    actual.2.meaning == first.meaning && first.meaning == some (.quantifier .universal) &&
    marker.cursor.modality.isNone
#guard supportedEditions.all fun e => concord117 e == some true

private def discretionary117 (e : Edition) : Option Bool := do
  let db ← (registryFor [article117]).toOption
  let selected ← (db.atEdition (article117.key `revenueUse) e).toOption
  let expected ← (query selected `revenueUse.autonomousDetermination).toOption
  let host ← expected.cursor.parent?
  for name in [`revenueUse.allocate] do
    let action ← (query selected name).toOption
    let frame ← (action.cursor.predicateContentFor none).toOption
    let [marker] ← frame.lexicalModifiers.toOption | none
    guard (marker.marker.id == expected.id && marker.host.id == host.id &&
      marker.meaning == .lexicalModifier .autonomousDetermination &&
      marker.marker.modality.isNone && frame.predicate.id == action.id)
  return true
#guard supportedEditions.all fun e => discretionary117 e == some true
CNLAW-END-TESTS -/

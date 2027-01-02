import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article122
  retained_from .enacted1982
  source 122
  where
  | S ethnicDevelopmentSupport source "1"
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state
    | ADP .adjunction .obl
      | ADP "从"
      | NOUN .obl as supportMeans
        | NOUN .adjunction .nmod
          | NOUN "财政" => model fiscal : ObjectId := ⟨"cn.constitution.art122.fiscal"⟩
          | PUNCT "、"
          | NOUN "物资" .conj => model material : ObjectId := ⟨"cn.constitution.art122.material"⟩
          | PUNCT "、"
          | NOUN "技术" .conj => model technology : ObjectId := ⟨"cn.constitution.art122.technology"⟩
        | PART "等" .det => model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive
        | NOUN "方面" => model supportScope : ObjectId := ⟨"cn.constitution.art122.supportMeans"⟩
    | VERB model mode : NKind := .duty
      | VERB "帮助" => model help : ObjectId := ⟨"cn.constitution.art122.help"⟩
      | S .ccomp
        | NOUN .nsubj
          | DET "各" .det => model allMinorityGroups : ScopeQuantifier := .universal
          | NOUN "少数民族" => use_term protectionAndRelations.minorityTerm as ethnic
        | VERB
          | ADV "加速" .advmod => model increasedRate : LexicalPredicateModifier := .increasedRate
          | VERB "发展" => model develop : ObjectId := ⟨"cn.constitution.art122.develop"⟩
          | NOUN .obj
            | NOUN "经济建设" => model economy : ObjectId := ⟨"cn.constitution.art122.economicDevelopment"⟩
            | CCONJ "和"
            | NOUN .conj
              | NOUN "文化建设" => model cultureConstruction := CnLaw.Semantics.Constitution.LocalCongressPowers.localGuarantee.culture
              | NOUN "事业" => model culture : ObjectId := ⟨"cn.constitution.art122.culturalDevelopment"⟩
    | PUNCT "。"
  | S ethnicTrainingSupport source "2"
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state
    | VERB model mode : NKind := .duty
      | VERB "帮助" => model help := ethnicDevelopmentSupport.help
      | S .ccomp
        | NOUN "民族自治地方" .nsubj => model areaTarget := autonomousAreas.place
        | VERB
          | ADP .adjunction .obl
            | ADP "从"
            | NOUN "当地民族" .obl => model source : ObjectId := ⟨"cn.constitution.art122.localEthnicGroup"⟩
            | ADP "中" .case
          | ADV "大量" .advmod => model trainingScale : CnLaw.Quantitative.QuantityCriterion := (.qualitative .count ⟨"从当地民族中培养的本条人才", "按适用培养安排及人才范围计人数"⟩)
          | VERB "培养" => model train : ObjectId := ⟨"cn.constitution.art122.train"⟩
          | NOUN .obj
            | NOUN "各级干部" => model cadres : ObjectId := ⟨"cn.constitution.art122.cadres"⟩
            | PUNCT "、"
            | NOUN "各种专业人才" .conj => model professionals : ObjectId := ⟨"cn.constitution.art122.professionals"⟩
            | CCONJ "和"
            | NOUN "技术工人" .conj => model technicians : ObjectId := ⟨"cn.constitution.art122.technicalWorkers"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«122-AutonomousSupport»
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«099-LocalCongressPowers»
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article122] article122).any fun rows => rows.length == 12 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

private def lexical122 (e : Edition) : Option Bool := do
  let db ← (registryFor [article122]).toOption
  let selected ← (db.atEdition (article122.key `ethnicDevelopmentSupport) e).toOption
  let marker ← (query selected `ethnicDevelopmentSupport.increasedRate).toOption
  guard (marker.cursor.spelling == "加速" &&
    marker.cursor.binding.bind (·.meaning) == some (.lexicalModifier .increasedRate) &&
    marker.cursor.node.row.grammar.dependency == some .advmod && marker.cursor.modality.isNone)
  return true
#guard supportedEditions.all fun e => lexical122 e == some true

-- A neutral shared definition does not import the originating legal rule.
private def sharedDomains122 (e : Edition) : Option Bool := do
  let db ← (registryFor [article122,LocalCongressPowers.article99]).toOption
  let missing ← (registryFor [article122]).toOption
  let rows : List (Lean.Name × Lean.Name × String × Article Edition Label Bindings × Lean.Name × Lean.Name × String × String) := [
    (`ethnicDevelopmentSupport, `ethnicDevelopmentSupport.cultureConstruction, "文化建设", LocalCongressPowers.article99, `localGuarantee, `localGuarantee.culture, "文化建设", "cn.field.culturalConstruction")]
  for (owner,field,word,origin,originOwner,originField,originWord,expected) in rows do
    let selected ← (db.atEdition (article122.key owner) e).toOption
    let source ← (db.atEdition (origin.key originOwner) e).toOption
    let hit ← (query selected field).toOption
    let original ← (query source originField).toOption
    let [trace] ← hit.cursor.semanticPayloadsWithOrigin.toOption | none
    let [value] ← hit.cursor.semanticPayloads.toOption | none
    guard (hit.cursor.spelling == word && original.cursor.spelling == originWord &&
      trace.value == value && value.identity == some ⟨expected⟩ && value.meaning.isNone &&
      trace.steps.any (fun step => step.owner == origin.key originOwner &&
        step.evidence == some (evidence original)) &&
      selected.record.site.identity != source.record.site.identity)
    let without ← (missing.atEdition (article122.key owner) e).toOption
    let unbound ← (query without field).toOption
    guard unbound.cursor.semanticPayloads.toOption.isNone
  return true
#guard supportedEditions.all fun e => sharedDomains122 e == some true

private def minorityScope122 (e : Edition) : Option Bool := do
  let db ← (registryFor [article122]).toOption
  let selected ← (db.atEdition (article122.key `ethnicDevelopmentSupport) e).toOption
  let marker ← (query selected `ethnicDevelopmentSupport.allMinorityGroups).toOption
  let group ← (query selected `ethnicDevelopmentSupport.ethnic).toOption
  let subject ← marker.cursor.parent?
  let [det,head] ← subject.children | none
  return marker.id == det.id && group.id == head.id &&
    marker.cursor.binding.bind (·.meaning) == some (.quantifier .universal) &&
    marker.cursor.node.row.grammar.dependency == some .det && marker.cursor.modality.isNone
#guard supportedEditions.all fun e => minorityScope122 e == some true
CNLAW-END-TESTS -/

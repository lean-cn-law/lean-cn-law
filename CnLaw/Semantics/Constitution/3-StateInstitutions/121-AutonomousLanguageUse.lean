import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article121
  retained_from .enacted1982
  source 121
  where
  | S languageUse source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "民族自治地方" => model agencyArea := autonomousAreas.place => { syntaxRef := some `agencyArea }
        | PART "的" .case
      | NOUN "自治机关" => model agency := autonomousComposition.autonomyOrganRole
    | S .adjunction .advcl condition execute
      | ADP "在"
      | VERB
        | VERB "执行" => model execute : ObjectId := ⟨"cn.constitution.art121.executeFunctions"⟩
        | NOUN "职务" .obj => model officialFunctions : ObjectId := ⟨"cn.subject.officialFunctions"⟩
      | PART "的时候" .mark => model executionTime : Tense.Connective.Relation := .when_
    | PUNCT "，"
    | VERB model mode : NKind := .duty
      | ADP .adjunction .obl condition prescription
        | ADP "依照"
        | NOUN .obl
          | NOUN .adjunction .nmod
            | NOUN .nmod
              | DET "本" .det => model ownArea : ReferentConstraint := (.sameFromSource `agencyArea)
              | NOUN "民族自治地方" => model ordinanceArea := languageUse.agencyArea
            | NOUN "自治条例" => use_term legislativeAuthority.autonomyOrdinanceTerm as ordinance
            | PART "的"
          | NOUN "规定" => model prescription : ObjectId := ⟨"cn.constitution.art121.ordinancePrescription"⟩
      | PUNCT "，"
      | VERB "使用" => model use : ObjectId := ⟨"cn.constitution.art121.useLanguages"⟩
      | NOUN .obj
        | ADJ .adjunction .amod
          | NOUN "当地" .obl => model localArea : ReferentConstraint := (.sameFromSource `agencyArea)
          | ADJ "通用" => model common : ObjectId := ⟨"cn.constitution.art121.locallyCommon"⟩
          | PART "的" .case
        | NOUN .nummod .any model minimum : NumericComparison true true := .ge
          | NOUN
            | NUM "一" .nummod => model one : Nat := 1
            | NOUN "种" => model countUnit : CnLaw.Quantitative.Unit := .count
          | CCONJ "或者" .any
          | NOUN .conj
            | NUM "几" .nummod => model several : CnLaw.Quantitative.IndefiniteCardinality := .unspecified
            | NOUN "种" => model severalUnit := languageUse.countUnit
          , { description := "一种或几种均可，至少一种；不指定实际语种。" }
        | NOUN "语言文字" => model languages : ObjectId := ⟨"cn.constitution.art121.languages"⟩ => { explanation := "实际使用一种或几种当地通用语言文字，不能推定固定语种。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«121-AutonomousLanguageUse»
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Facts
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article121] article121).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6
private def executionTime121 (e : Edition) : Option Bool := do
  let db ← (registryFor [article121]).toOption
  let selected ← (db.atEdition (article121.key `languageUse) e).toOption
  let root ← (query selected `languageUse).toOption
  let (inputs,_) ← root.conditionInputs.toOption
  let marker ← (query selected `languageUse.executionTime).toOption
  let expected ← (query selected `languageUse.execute).toOption
  let functions ← (query selected `languageUse.officialFunctions).toOption
  let scope ← marker.cursor.parent?
  let act ← (query selected `languageUse.use).toOption
  let frame ← (act.cursor.predicateContentFor none).toOption
  let [relative] ← frame.relativeEventTimes.toOption | none
  let [event] := relative.referencePredicates | none
  return relative.marker.id == marker.id && relative.reference.id == scope.id &&
    marker.cursor.spelling == "的时候" && relative.relation == .when_ &&
    event.predicate.id == expected.id && event.object.any (·.spelling == "职务") &&
    event.object.map Cursor.id == some functions.id &&
    functions.cursor.objectId.toOption == some ⟨"cn.subject.officialFunctions"⟩ &&
    functions.cursor.objectId.toOption != some ⟨"cn.role.office"⟩ &&
    functions.cursor.modality.isNone &&
    event.subject.isNone && frame.subject.isSome && marker.cursor.modality.isNone &&
    inputs.inputs.contains `languageUse.execute && inputs.inputs.contains `languageUse.prescription
#guard supportedEditions.all fun e => executionTime121 e == some true
CNLAW-END-TESTS -/

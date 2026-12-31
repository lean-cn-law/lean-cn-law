import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article115
  retained_from .enacted1982
  source 115
  where
  | S autonomyPowers source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "自治区" => use_term divisionOutline.autonomousRegionTerm as regionKind
        | PUNCT "、"
        | NOUN "自治州" .conj => use_term divisionOutline.autonomousPrefectureTerm as prefectureKind
        | PUNCT "、"
        | NOUN "自治县" .conj => use_term divisionOutline.autonomousCountyTerm as countyKind
        | PART "的"
      | NOUN "自治机关" => model agency := autonomousComposition.autonomyOrganRole
    | VERB model ordinaryKind : NKind := .power
      | VERB "行使" => model exerciseOrdinary : ObjectId := ⟨"cn.constitution.art115.exerciseLocalPowers"⟩
      | NOUN .obj
        | S .adjunction .acl
          | NOUN "宪法第三章第五节" .nsubj => model citedPart : ObjectId := ⟨"cn.constitution.chapter3.section5"⟩ => { explanation := "指向本宪法规定的地方国家机关职权。" }
          | VERB "规定"
          | PART "的"
        | NOUN "地方国家机关的职权"
    | PUNCT "，"
    | VERB .conj model autonomyKind : NKind := .power
      | ADV "同时" .advmod => model parallelApplication : LexicalModifier := .parallelApplication
      | ADP .adjunction .obl
        | ADP "依照"
        | NOUN .obl
          | S .adjunction .acl
            | NOUN .nsubj
              | NOUN "宪法" => use_term constitutionStatus.constitutionTerm as constitution
              | PUNCT "、"
              | NOUN "民族区域自治法" .conj
              | CCONJ "和"
              | NOUN "其他法律" .conj
            | VERB "规定"
            | PART "的"
          | NOUN "权限"
      | VERB "行使" => model exerciseAutonomy : ObjectId := ⟨"cn.constitution.art115.exerciseAutonomy"⟩
      | NOUN "自治权" .obj => use_term regionalAutonomy.autonomyPowerTerm as autonomyPower
    | PUNCT "，"
    | VERB .conj model implementationKind : NKind := .duty
      | ADP .adjunction .obl
        | ADP "根据"
        | NOUN "本地方实际情况" .obl
      | VERB "贯彻执行" => model implement : ObjectId := ⟨"cn.constitution.art115.implementStateRules"⟩
      | NOUN .obj
        | NOUN "国家的" .nmod
        | NOUN
          | NOUN "法律" => use_term constitutionalSupremacy.nationalLawTerm as law
          | PUNCT "、"
          | NOUN "政策" .conj
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«115-AutonomousPowers»
import CnLaw.Kernel.Syntax.Tree.Predication
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article115] article115).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6
private def sourceFocus115 (e : Edition) : Option Bool := do
  let db ← (registryFor [article115]).toOption
  let selected ← (db.atEdition (article115.key `autonomyPowers) e).toOption
  let expected ← (query selected `autonomyPowers.parallelApplication).toOption
  let act ← (query selected `autonomyPowers.exerciseAutonomy).toOption
  let host ← expected.cursor.parent?
  let frame ← (act.cursor.predicateContentFor none).toOption
  let [marker] ← frame.lexicalModifiers.toOption | none
  guard (marker.marker.id == expected.id && marker.host.id == host.id &&
    marker.meaning == .lexicalModifier .parallelApplication && expected.cursor.spelling == "同时" &&
    expected.cursor.modality.isNone && expected.cursor.objectReference.toOption.isNone)
  let unrelated ← (query selected `autonomyPowers.exerciseOrdinary).toOption
  let other ← (unrelated.cursor.predicateContentFor none).toOption
  guard (other.lexicalModifiers.toOption.any (fun rows =>
    !rows.any (·.meaning == .lexicalModifier .parallelApplication)))
  return true
#guard supportedEditions.all fun e => sourceFocus115 e == some true
CNLAW-END-TESTS -/

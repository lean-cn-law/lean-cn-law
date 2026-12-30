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
    | ADP .adjunction .advcl condition execute
      | ADP "在"
      | VERB .advcl
        | VERB "执行" => model execute : ObjectId := ⟨"cn.constitution.art121.executeFunctions"⟩
        | NOUN "职务" .obj
        | NOUN "的时候"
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
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«121-AutonomousLanguageUse»
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article121] article121).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6
CNLAW-END-TESTS -/

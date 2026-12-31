import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph13
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S constitutionStatus source "13[1]"
    | NOUN .nsubj
      | DET "本" .det => model thisInstrument : ReferentConstraint := .currentInstrument
      | NOUN "宪法" export_term constitutionTerm => model constitution : ObjectId := ⟨"cn.constitution"⟩
    | S
      | S
        | ADP .adjunction .obl
          | ADP "以"
          | NOUN .obl
            | NOUN .adjunction .nmod
              | NOUN "法律" => model law : ObjectId := ⟨"cn.preamble.lawForm"⟩
              | PART "的" .case
            | NOUN "形式" => model legalForm : ObjectId := ⟨"cn.preamble.constitutionalLegalForm"⟩
        | VERB
          | VERB "确认" => model confirmAchievements : ObjectId := ⟨"cn.preamble.confirmPeoplesHistoricalAchievements"⟩
          | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
          | NOUN "中国各族人民奋斗的成果" .obj => model historicalAchievements : ObjectId := ⟨"cn.preamble.peoplesStruggleAchievements"⟩
      | PUNCT "，"
      | S .conj
        | VERB
          | VERB "规定" => model prescribeFundamentals : ObjectId := ⟨"cn.preamble.prescribeFundamentalInstitutionsTasks"⟩
          | PART "了" .aux => model perfective2 : Aspect.ViewpointType := .perfective
          | NOUN .obj
            | NOUN .adjunction .nmod
              , { adjunctDistribution := .distributive }
              | NOUN "国家" => use_term preamble.paragraph5.sentence1.prcTerm as state
              | PART "的" .case
            | NOUN
              | NOUN "根本制度" => model fundamentalInstitutions : ObjectId := ⟨"cn.preamble.nationalFundamentalInstitutions"⟩
              | CCONJ "和"
              | NOUN "根本任务" .conj => model fundamentalTasks : ObjectId := ⟨"cn.preamble.nationalFundamentalTasks"⟩
      | PUNCT "，"
      | S .conj as basicLaw
        | AUX "是" .cop
        | NOUN
          | NOUN .adjunction .nmod
            | NOUN "国家" => use_term preamble.paragraph5.sentence1.prcTerm as basicLawState
            | PART "的" .case
          | NOUN "根本法" => model basicLawKind : ObjectId := ⟨"cn.preamble.fundamentalLaw"⟩
      | PUNCT "，"
      | S .conj as supremeEffect
        | VERB
          | VERB "具有" => model possessLegalEffect : ObjectId := ⟨"cn.preamble.possessConstitutionalLegalEffect"⟩
          | NOUN .obj
            | ADJ "最高" .amod => model legalExtremum : SourceOperation := .upperExtremum
            | PART "的" .case
            | NOUN "法律效力" => model legalEffect : ObjectId := ⟨"cn.preamble.constitutionalLegalEffect"⟩
    | PUNCT "。"

  | S constitutionalDuty source "13[2]"
    | NOUN .nsubj
      | NOUN "全国各族人民" => model peoples : ObjectId := ⟨"cn.preamble.allEthnicPeoples"⟩
      | PUNCT "、"
      | NOUN .conj
        | DET "一切" .det => model allInstitutions : CnLaw.LegalModel.ScopeQuantifier := .universal
        | NOUN
          | NOUN "国家机关" export_term stateOrgansTerm => model organs : ObjectId := ⟨"cn.category.stateOrgans"⟩
          | CCONJ "和"
          | NOUN "武装力量" .conj export_term armedForcesTerm => model forces : ObjectId := ⟨"cn.category.armedForces"⟩
      | PUNCT "、"
      | NOUN .conj
        | NOUN
          | DET "各" .det => model allParties : CnLaw.LegalModel.ScopeQuantifier := .universal
          | NOUN "政党" export_term politicalPartiesTerm => model parties : ObjectId := ⟨"cn.category.politicalParties"⟩
        | CCONJ "和"
        | NOUN .conj
          | DET "各" .det => model allAssociations : CnLaw.LegalModel.ScopeQuantifier := .universal
          | NOUN "社会团体" export_term socialAssociationsTerm => model associations : ObjectId := ⟨"cn.category.socialAssociations"⟩
      | PUNCT "、"
      | NOUN .conj
        | DET "各" .det => model allUnits : CnLaw.LegalModel.ScopeQuantifier := .universal
        | NOUN "企业事业组织" export_term enterpriseInstitutionTerm => model units : ObjectId := ⟨"cn.category.enterpriseAndInstitutionOrganizations"⟩
    | PUNCT "，"
    | VERB
      | VERB as guidingRule
        | ADV "都" .advmod => model all : CnLaw.LegalModel.ScopeQuantifier := .universal
        | AUX "必须" .aux => model duty : CnLaw.NKind := .duty
        | ADP .adjunction .obl
          | ADP "以"
          | NOUN "宪法" .obl => use_term constitutionStatus.constitutionTerm as constitution
        | VERB "为" => model guide : ObjectId := ⟨"cn.preamble.takeAsGuideline"⟩
        | NOUN .obj
          | ADJ "根本" .amod => model fundamentalGuidelineQualifier : ObjectId := ⟨"cn.preamble.fundamentalGuidelineQualifier"⟩
          | PART "的" .case
          | NOUN "活动准则" => model guideline : ObjectId := ⟨"cn.preamble.basicActivityGuideline"⟩
      | PUNCT "，"
      | CCONJ "并且"
      | VERB .conj as implementationDuty
        | VERB "负有" => model assign : CnLaw.NormativeAscription := .ascribes
        | NOUN .obj
          | VERB .adjunction .acl
            | VERB
              | VERB "维护" => model respect : ObjectId := ⟨"cn.preamble.maintainDignity"⟩
              | NOUN "宪法尊严" .obj => model dignity : ObjectId := ⟨"cn.preamble.constitutionalDignity"⟩
            | PUNCT "、"
            | VERB .conj
              | VERB "保证" => model ensure : ObjectId := ⟨"cn.preamble.ensureImplementation"⟩
              | NOUN "宪法实施" .obj => model implementation : ObjectId := ⟨"cn.preamble.constitutionalImplementation"⟩
            | PART "的" .case
          | NOUN "职责" => model implementationKind : CnLaw.NKind := .duty
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph13

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph13.preamble (.ordinary 0) 13
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
private def currentInstrument13 (e : Edition) : Option Bool := do
  let a := CnLaw.Semantics.Constitution.Preamble.Paragraph13.preamble
  let db ← (registryFor [a]).toOption
  let s ← (db.atEdition (a.key `constitutionStatus) e).toOption
  let marker ← (query s `constitutionStatus.thisInstrument).toOption
  let constitution ← (query s `constitutionStatus.constitution).toOption
  let witness ← marker.cursor.currentInstrumentReference.toOption
  return marker.cursor.spelling == "本" && witness.marker.id == marker.id &&
    witness.head.id == constitution.id && witness.instrument == s.record.site.source.provision.law &&
    witness.instrument == .registered s.ref.instrument &&
    marker.cursor.objectReference.toOption.isNone && marker.cursor.modality.isNone &&
    constitution.cursor.currentInstrumentReference.toOption.isNone
#guard supportedEditions.all fun e => currentInstrument13 e == some true
CNLAW-END-TESTS -/

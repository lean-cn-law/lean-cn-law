import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph10
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S constructionDuty source "10[1]"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "社会主义" => use_term preamble.paragraph6.sentence1.socialismTerm as socialistIdeology
        | PART "的" .case
      | NOUN "建设事业" => model construction : ObjectId := ⟨"cn.preamble.socialistConstruction"⟩
    | VERB
      | AUX "必须" .aux => model duty : CnLaw.NKind := .duty
      | VERB
        | VERB
          | VERB "依靠" => model relyOn : ObjectId := ⟨"cn.preamble.relyOnWorkersPeasantsIntellectuals"⟩
          | NOUN .obj
            | NOUN "工人" => model workers : ObjectId := ⟨"cn.preamble.workerPersons"⟩
            | PUNCT "、"
            | NOUN "农民" .conj => model peasants : ObjectId := ⟨"cn.preamble.peasantPersons"⟩
            | CCONJ "和"
            | NOUN "知识分子" .conj => model intellectuals : ObjectId := ⟨"cn.preamble.intellectualPersons"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "团结" => model uniteEligibleForces : ObjectId := ⟨"cn.preamble.uniteEligibleForces"⟩
          | NOUN .obj
            | DET "一切" .det => model allEligible : CnLaw.LegalModel.ScopeQuantifier := .universal
            | VERB .adjunction .acl
              | AUX "可以" .aux =>
                  model capabilityForce : ModalForce := .possibility =>
                    model capabilityFlavor : ModalFlavor := .circumstantial
              | VERB "团结" => model unite : ObjectId := ⟨"cn.preamble.uniteEligibleForcesCapability"⟩
              | PART "的" .case
            | NOUN "力量" => model eligibleForces : ObjectId := ⟨"cn.preamble.unitableForces"⟩
    | PUNCT "。"

  | S paragraph10.sentence2 source "10[2]" retained_from .enacted1982 through .amended1999
    | NOUN "在长期的革命和建设过程中" .obl => model historicalPeriod : ObjectId := ⟨"cn.preamble.revolutionConstructionPeriod"⟩
    | PUNCT "，"
    | S
      | VERB
        | ADV "已经" .advmod => model perfect1 : Aspect.ViewpointType := .perfect
        | VERB "结成" => model formFront : ObjectId := ⟨"cn.preamble.formPatrioticUnitedFront"⟩
        | NOUN .obj
          | VERB .adjunction .acl
            | ADP .adjunction .obl
              | ADP "由"
              | PROPN "中国共产党" .obl => use_term preamble.paragraph5.sentence1.cpcTerm as party
            | VERB "领导" => model leadFront : ObjectId := ⟨"cn.preamble.leadPatrioticUnitedFront"⟩
            | PART "的" .case
          | PUNCT "，"
          | VERB .adjunction .acl
            | VERB "有" => model participationExists : CnLaw.LegalModel.ScopeQuantifier := .existential
            | S .ccomp
              | NOUN .nsubj
                | NOUN "各民主党派" => model democraticParties : ObjectId := ⟨"cn.preamble.democraticParties"⟩
                | CCONJ "和"
                | NOUN "各人民团体" .conj => model peoplesGroups : ObjectId := ⟨"cn.preamble.peoplesGroups"⟩
              | VERB "参加" => model participateFront : ObjectId := ⟨"cn.preamble.participatePatrioticUnitedFront"⟩
            | PART "的" .case
          | PUNCT "，"
          | VERB .adjunction .acl
            | VERB "包括" => model includeParticipants : ObjectId := ⟨"cn.preamble.includePatrioticUnitedFrontParticipants"⟩
            | NOUN "全体社会主义劳动者、拥护社会主义的爱国者和拥护祖国统一的爱国者" .obj => model memberScope : ObjectId := ⟨"cn.preamble.frontMembershipScope1982"⟩
            | PART "的" .case
          | ADJ "广泛" .amod => model broadScope : LexicalModifier := .broadScope
          | PART "的" .case
          | NOUN "爱国统一战线" => model unitedFront : ObjectId := ⟨"cn.preamble.patrioticUnitedFront"⟩
    | PUNCT "，"
    | S .conj
      | NOUN "这个统一战线" .nsubj => model referredFront := preamble.paragraph10.sentence2.unitedFront
      | VERB
        | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
        | ADV "继续" .advmod => model continuation1 : Aspect.Phasal := .continuation
        | VERB
          | VERB "巩固" => model consolidateFront : ObjectId := ⟨"cn.preamble.consolidatePatrioticUnitedFront"⟩
          | CCONJ "和"
          | VERB "发展" .conj => model developFront : ObjectId := ⟨"cn.preamble.developPatrioticUnitedFront"⟩
    | PUNCT "。"

  | S paragraph10.sentence2 source "10[2]" retained_from .amended2004 through .amended2004
    | NOUN "在长期的革命和建设过程中" .obl => model historicalPeriod : ObjectId := ⟨"cn.preamble.revolutionConstructionPeriod"⟩
    | PUNCT "，"
    | S
      | VERB
        | ADV "已经" .advmod => model perfect1 : Aspect.ViewpointType := .perfect
        | VERB "结成" => model formFront : ObjectId := ⟨"cn.preamble.formPatrioticUnitedFront"⟩
        | NOUN .obj
          | VERB .adjunction .acl
            | ADP .adjunction .obl
              | ADP "由"
              | PROPN "中国共产党" .obl => use_term preamble.paragraph5.sentence1.cpcTerm as party
            | VERB "领导" => model leadFront : ObjectId := ⟨"cn.preamble.leadPatrioticUnitedFront"⟩
            | PART "的" .case
          | PUNCT "，"
          | VERB .adjunction .acl
            | VERB "有" => model participationExists : CnLaw.LegalModel.ScopeQuantifier := .existential
            | S .ccomp
              | NOUN .nsubj
                | NOUN "各民主党派" => model democraticParties : ObjectId := ⟨"cn.preamble.democraticParties"⟩
                | CCONJ "和"
                | NOUN "各人民团体" .conj => model peoplesGroups : ObjectId := ⟨"cn.preamble.peoplesGroups"⟩
              | VERB "参加" => model participateFront : ObjectId := ⟨"cn.preamble.participatePatrioticUnitedFront"⟩
            | PART "的" .case
          | PUNCT "，"
          | VERB .adjunction .acl
            | VERB "包括" => model includeParticipants : ObjectId := ⟨"cn.preamble.includePatrioticUnitedFrontParticipants"⟩
            | NOUN "全体社会主义劳动者、社会主义事业的建设者、拥护社会主义的爱国者和拥护祖国统一的爱国者" .obj => model memberScope : ObjectId := ⟨"cn.preamble.frontMembershipScope2004"⟩
            | PART "的" .case
          | ADJ "广泛" .amod => model broadScope : LexicalModifier := .broadScope
          | PART "的" .case
          | NOUN "爱国统一战线" => model unitedFront : ObjectId := ⟨"cn.preamble.patrioticUnitedFront"⟩
    | PUNCT "，"
    | S .conj
      | NOUN "这个统一战线" .nsubj => model referredFront := preamble.paragraph10.sentence2.unitedFront
      | VERB
        | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
        | ADV "继续" .advmod => model continuation1 : Aspect.Phasal := .continuation
        | VERB
          | VERB "巩固" => model consolidateFront : ObjectId := ⟨"cn.preamble.consolidatePatrioticUnitedFront"⟩
          | CCONJ "和"
          | VERB "发展" .conj => model developFront : ObjectId := ⟨"cn.preamble.developPatrioticUnitedFront"⟩
    | PUNCT "。"

  | S paragraph10.sentence2 source "10[2]" retained_from .amended2018
    | NOUN "在长期的革命、建设、改革过程中" .obl => model historicalPeriod : ObjectId := ⟨"cn.preamble.revolutionConstructionReformPeriod"⟩
    | PUNCT "，"
    | S
      | VERB
        | ADV "已经" .advmod => model perfect1 : Aspect.ViewpointType := .perfect
        | VERB "结成" => model formFront : ObjectId := ⟨"cn.preamble.formPatrioticUnitedFront"⟩
        | NOUN .obj
          | VERB .adjunction .acl
            | ADP .adjunction .obl
              | ADP "由"
              | PROPN "中国共产党" .obl => use_term preamble.paragraph5.sentence1.cpcTerm as party
            | VERB "领导" => model leadFront : ObjectId := ⟨"cn.preamble.leadPatrioticUnitedFront"⟩
            | PART "的" .case
          | PUNCT "，"
          | VERB .adjunction .acl
            | VERB "有" => model participationExists : CnLaw.LegalModel.ScopeQuantifier := .existential
            | S .ccomp
              | NOUN .nsubj
                | NOUN "各民主党派" => model democraticParties : ObjectId := ⟨"cn.preamble.democraticParties"⟩
                | CCONJ "和"
                | NOUN "各人民团体" .conj => model peoplesGroups : ObjectId := ⟨"cn.preamble.peoplesGroups"⟩
              | VERB "参加" => model participateFront : ObjectId := ⟨"cn.preamble.participatePatrioticUnitedFront"⟩
            | PART "的" .case
          | PUNCT "，"
          | VERB .adjunction .acl
            | VERB "包括" => model includeParticipants : ObjectId := ⟨"cn.preamble.includePatrioticUnitedFrontParticipants"⟩
            | NOUN "全体社会主义劳动者、社会主义事业的建设者、拥护社会主义的爱国者、拥护祖国统一和致力于中华民族伟大复兴的爱国者" .obj => model memberScope : ObjectId := ⟨"cn.preamble.frontMembershipScope2018"⟩
            | PART "的" .case
          | ADJ "广泛" .amod => model broadScope : LexicalModifier := .broadScope
          | PART "的" .case
          | NOUN "爱国统一战线" => model unitedFront : ObjectId := ⟨"cn.preamble.patrioticUnitedFront"⟩
    | PUNCT "，"
    | S .conj
      | NOUN "这个统一战线" .nsubj => model referredFront := preamble.paragraph10.sentence2.unitedFront
      | VERB
        | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
        | ADV "继续" .advmod => model continuation1 : Aspect.Phasal := .continuation
        | VERB
          | VERB "巩固" => model consolidateFront : ObjectId := ⟨"cn.preamble.consolidatePatrioticUnitedFront"⟩
          | CCONJ "和"
          | VERB "发展" .conj => model developFront : ObjectId := ⟨"cn.preamble.developPatrioticUnitedFront"⟩
    | PUNCT "。"

  | S cppccRole source "10[3]"
    | PROPN "中国人民政治协商会议" .nsubj export_term cppccTerm =>
        model cppcc : ObjectId := ⟨"cn-cppcc"⟩
    | S
      | S
        | AUX "是" .cop
        | NOUN
          | VERB .adjunction .acl
            | VERB "有" => model possessRepresentation : ObjectId := ⟨"cn.preamble.possessBroadRepresentation"⟩
            | NOUN "广泛代表性" .obj => model broadRepresentation : ObjectId := ⟨"cn.preamble.broadRepresentation"⟩
            | PART "的" .case
          | NOUN "统一战线组织" => model frontOrganization : ObjectId := ⟨"cn.preamble.unitedFrontOrganization"⟩
      | PUNCT "，"
      | S .conj
        | NOUN "过去" .obl =>
            model pastRelation : Tense.Connective.Relation := .before =>
              model pastPerspective : ReferentConstraint := .discoursePerspective
        | VERB
          | VERB "发挥" => model performHistoricalRole : ObjectId := ⟨"cn.preamble.performCppccHistoricalRole"⟩
          | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
          | NOUN "重要的历史作用" .obj => model historicRole : ObjectId := ⟨"cn.preamble.cppccHistoricRole"⟩
      | PUNCT "，"
      | S .conj
        | NOUN "今后" .obl =>
            model futureRelation : Tense.Connective.Relation := .after =>
              model futurePerspective : ReferentConstraint := .discoursePerspective
        | NOUN "在国家政治生活、社会生活和对外友好活动中" .obl => model activityContext : ObjectId := ⟨"cn.preamble.cppccPublicActivityContext"⟩
        | PUNCT "，"
        | NOUN "在进行社会主义现代化建设、维护国家的统一和团结的斗争中" .obl => model modernizationContext : ObjectId := ⟨"cn.preamble.cppccModernizationNationalUnityContext"⟩
        | PUNCT "，"
        | VERB
          | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
          | ADV "进一步" .advmod => model furtherProgression : LexicalPredicateModifier := .furtherProgression
          | VERB "发挥" => model performFutureRole : ObjectId := ⟨"cn.preamble.performCppccFutureRole"⟩
          | NOUN "它的重要作用" .obj => model futureRole : ObjectId := ⟨"cn.preamble.cppccFutureRole"⟩
    | PUNCT "。"

  | S paragraph10.sentence4 source "10[4]" retained_from .amended1993
    | NOUN .nsubj
      | VERB .adjunction .acl
        | PROPN "中国共产党" .nsubj => use_term preamble.paragraph5.sentence1.cpcTerm as party
        | VERB "领导" => model leadCooperation : ObjectId := ⟨"cn.preamble.leadMultipartyCooperationConsultation"⟩
        | PART "的" .case
      | NOUN
        | NOUN "多党合作" => model multipartyCooperation : ObjectId := ⟨"cn.preamble.multipartyCooperation"⟩
        | CCONJ "和"
        | NOUN "政治协商制度" .conj => model politicalConsultationSystem : ObjectId := ⟨"cn.preamble.politicalConsultationSystem"⟩
    | VERB
      | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
      | ADV "长期" .advmod => model extendedDuration : LexicalPredicateModifier := .extendedDuration
      | VERB
        | VERB "存在" => model continueExistence : ObjectId := ⟨"cn.preamble.continueMultipartyCooperationExistence"⟩
        | CCONJ "和"
        | VERB "发展" .conj => model continueDevelopment : ObjectId := ⟨"cn.preamble.continueMultipartyCooperationDevelopment"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph10

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«010-UnitedFront»
import CnLaw.Kernel.Syntax.Tree.Predication

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph10.preamble (.ordinary 0) 10
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (show Option Bool from do
  let a := Preamble.Paragraph10.preamble
  let db ← (registryFor [a]).toOption
  for e in supportedEditions do
    let s ← (db.atEdition (a.key `cppccRole) e).toOption
    for (field,opposite,pred,word,direction) in
        [(`pastRelation,`futureRelation,`performHistoricalRole,"过去",(.before : Tense.Connective.Relation)),
         (`futureRelation,`pastRelation,`performFutureRole,"今后",.after)] do
      let marker ← (query s (`cppccRole ++ field)).toOption
      let other ← (query s (`cppccRole ++ opposite)).toOption
      let predicate ← (query s (`cppccRole ++ pred)).toOption
      let frame ← (predicate.cursor.predicateContentFor none).toOption
      let [time] ← frame.relativeEventTimes.toOption | none
      let scope ← marker.cursor.parent?
      guard (time.marker.id == marker.id && time.reference.id == marker.id &&
        time.governingScope.id == scope.id && time.relation == direction &&
        marker.cursor.spelling == word && marker.cursor.objectReference.toOption.isNone &&
        marker.cursor.modality.isNone && time.referencePredicates.isEmpty && time.preceding.isNone)
      -- The other conjunct cannot donate its temporal pro-form.
      let otherScope ← other.cursor.parent?
      guard (otherScope.id != scope.id && !(frame.obliques.any (·.id == other.id)) &&
        time.marker.id != other.id && (other.cursor.predicateContentFor none).toOption.isNone)
  return true) == some true
CNLAW-END-TESTS -/

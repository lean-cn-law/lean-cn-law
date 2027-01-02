import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph06
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph6.sentence1 source "6[1]"
    | S .adjunction .advcl
      | PROPN "中华人民共和国" .nsubj => use_term preamble.paragraph5.sentence1.prcTerm as polity
      | VERB "成立" => use_term preamble.paragraph5.sentence1.foundingEventTerm as foundingReference
      | PART "以后" .mark => model afterReference : Tense.Connective.Relation := .after
    | PUNCT "，"
    | NOUN "我国社会" .nsubj => model prcSociety : ObjectId := ⟨"cn.preamble.prcSociety"⟩
    | VERB
      | VERB
        | ADV "逐步" .advmod => model stagedChange : LexicalPredicateModifier := .stagedChange
        | VERB "实现" => model realizeTransition : ObjectId := ⟨"cn.preamble.realizeNewDemocraticSocialistTransition"⟩
        | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
        | NOUN .obj model transition : ObjectId := ⟨"cn.preamble.newDemocraticSocialistTransition"⟩
          | ADP .adjunction .nmod
            | ADP "由" => model originRole : ArgumentStructure.ThetaRole := .source
            | NOUN "新民主主义" .obl export_term newDemocracyTerm =>
                model newDemocracy : ObjectId := ⟨"cn.constitution.newDemocracy"⟩
          | ADP .adjunction .nmod
            | ADP "到" => model targetRole : ArgumentStructure.ThetaRole := .goal
            | NOUN "社会主义" .obl export_term socialismTerm => model ideology : ObjectId := ⟨"cn.constitution.socialism"⟩
          | PART "的" .case
          | NOUN "过渡"
    | PUNCT "。"

  | S paragraph6.sentence2 source "6[2]"
    | S
      | NOUN "生产资料私有制的社会主义改造" .nsubj => model socialistTransformation : ObjectId := ⟨"cn.preamble.socialistTransformationPrivateProductionMeans"⟩
      | VERB
        | ADV "已经" .advmod => model perfect1 : Aspect.ViewpointType := .perfect
        | VERB "完成" => model completeTransformation : ObjectId := ⟨"cn.preamble.completeSocialistTransformation"⟩
    | PUNCT "，"
    | S .conj
      | NOUN "人剥削人的制度" .nsubj => model exploitationSystem : ObjectId := ⟨"cn.preamble.personExploitingPersonSystem"⟩
      | VERB
        | ADV "已经" .advmod => model perfect2 : Aspect.ViewpointType := .perfect
        | VERB "消灭" => model abolishExploitation : ObjectId := ⟨"cn.preamble.abolishPersonExploitationSystem"⟩
    | PUNCT "，"
    | S .conj
      | NOUN "社会主义制度" .nsubj export_term socialistSystemTerm => model socialistSystem : ObjectId := ⟨"cn.constitution.socialistSystem"⟩
      | VERB
        | ADV "已经" .advmod => model perfect3 : Aspect.ViewpointType := .perfect
        | VERB "确立" => model establishSystem : ObjectId := ⟨"cn.preamble.establishSocialistSystem"⟩
    | PUNCT "。"

  | S paragraph6.sentence3 source "6[3]"
    | NOUN .nsubj
      | S .adjunction .acl
        | NOUN "工人阶级" .nsubj export_term workerClassTerm => model workers : ObjectId := ⟨"cn.constitution.workerClass"⟩
        | VERB "领导" export_term workerLeadershipTerm => model workerLeadership : ObjectId := ⟨"cn.relation.workingClassLeadership"⟩
        | PART "的" .case
      | PUNCT "、"
      | S .adjunction .acl
        | ADP .adjunction .obl
          | ADP "以"
          | NOUN "工农联盟" .obl export_term workerPeasantAllianceTerm => model alliance : ObjectId := ⟨"cn.constitution.workerPeasantAlliance"⟩
        | VERB "为" => model takeAsFoundation : ObjectId := ⟨"cn.preamble.takeWorkerPeasantAllianceAsFoundation"⟩
        | NOUN "基础" .obj export_term foundationTerm => model foundation : ObjectId := ⟨"cn.relation.stateNatureFoundation"⟩
        | PART "的" .case
      | NOUN "人民民主专政" export_term peoplesDemocraticDictatorshipTerm => model regime : ObjectId := ⟨"cn.constitution.peoplesDemocraticDictatorship"⟩
    | PUNCT "，"
    | S
      | ADV "实质上" .advmod => model substantiveFocus : LexicalModifier := .substantiveFocus
      | AUX "即" .cop
      | NOUN "无产阶级专政" => model proletarianDictatorship : ObjectId := ⟨"cn.preamble.proletarianDictatorship"⟩
    | PUNCT "，"
    | S .conj
      | VERB
        | VERB "得到" => model obtainDevelopment : ObjectId := ⟨"cn.preamble.obtainRegimeConsolidationDevelopment"⟩
        | NOUN .obj
          | NOUN "巩固" => model consolidation : ObjectId := ⟨"cn.preamble.regimeConsolidation"⟩
          | CCONJ "和"
          | NOUN "发展" .conj => model development : ObjectId := ⟨"cn.preamble.regimeDevelopment"⟩
    | PUNCT "。"

  | S plaHistory source "6[4]"
    | NOUN .nsubj
      | NOUN "中国人民" => use_term preamble.paragraph2.sentence2.chinesePeopleTerm as chinesePeople
      | CCONJ "和"
      | PROPN "中国人民解放军" .conj export_term plaTerm =>
          model pla : ObjectId := ⟨"cn-pla"⟩
    | VERB
      | VERB
        | VERB "战胜" => model defeatAggression : ObjectId := ⟨"cn.preamble.defeatImperialistHegemonistAggression"⟩
        | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
        | NOUN .obj
          | NOUN "帝国主义、霸权主义的侵略" => model aggression : ObjectId := ⟨"cn.preamble.imperialistHegemonistAggression"⟩
          | PUNCT "、"
          | NOUN "破坏" .conj => model disruption : ObjectId := ⟨"cn.preamble.imperialistHegemonistDisruption"⟩
          | CCONJ "和"
          | NOUN "武装挑衅" .conj => model armedProvocation : ObjectId := ⟨"cn.preamble.armedProvocation"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "维护" => model maintainIndependenceSecurity : ObjectId := ⟨"cn.preamble.maintainNationalIndependenceSecurity"⟩
        | PART "了" .aux => model perfective2 : Aspect.ViewpointType := .perfective
        | NOUN "国家的独立和安全" .obj => model independenceSecurity : ObjectId := ⟨"cn.preamble.nationalIndependenceSecurity"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "增强" => model strengthenDefense : ObjectId := ⟨"cn.preamble.strengthenDefense"⟩
        | PART "了" .aux => model perfective3 : Aspect.ViewpointType := .perfective
        | NOUN "国防" .obj export_term nationalDefenseTerm => model defense : ObjectId := ⟨"cn.preamble.nationalDefense"⟩
    | PUNCT "。"

  | S paragraph6.sentence5 source "6[5]"
    | S
      | NOUN "经济建设" .nsubj => model economicConstruction : ObjectId := ⟨"cn.preamble.economicConstruction"⟩
      | VERB
        | VERB "取得" => model achieveResult : ObjectId := ⟨"cn.preamble.achieveEconomicConstructionResults"⟩
        | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
        | NOUN "重大的成就" .obj => model results : ObjectId := ⟨"cn.preamble.economicConstructionResults"⟩
    | PUNCT "，"
    | S .conj
      | NOUN .nsubj model industrialSystem : ObjectId := ⟨"cn.preamble.independentSocialistIndustrialSystem"⟩
        | ADJ .adjunction .amod
          | ADJ "独立的" => model independentSystem : ObjectId := ⟨"cn.preamble.industrialSystemIndependence"⟩
          | PUNCT "、"
          | ADJ "比较完整的" .conj => model relativelyCompleteSystem : ObjectId := ⟨"cn.preamble.industrialSystemRelativeCompleteness"⟩
        | NOUN "社会主义" .nmod => use_term preamble.paragraph6.sentence1.socialismTerm as industrialIdeology
        | NOUN "工业" .nmod export_term industryTerm => model industry : ObjectId := ⟨"cn.domain.industry"⟩
        | NOUN "体系"
      | VERB
        | ADV "已经" .advmod => model perfect1 : Aspect.ViewpointType := .perfect
        | ADV "基本" .advmod => model approximateExtent : LexicalPredicateModifier := .approximateExtent
        | VERB "形成" => model formIndustrialSystem : ObjectId := ⟨"cn.preamble.formIndustrialSystem"⟩
    | PUNCT "，"
    | S .conj
      | NOUN .nsubj model agriculture : ObjectId := ⟨"cn.preamble.agriculturalProduction"⟩
        | NOUN "农业" .nmod export_term agricultureTerm => model agriculturalDomain : ObjectId := ⟨"cn.domain.agriculture"⟩
        | NOUN "生产"
      | VERB
        | ADV "显著" .advmod => model markedDegree : LexicalPredicateModifier := .markedDegree
        | VERB "提高" => model improveAgriculture : ObjectId := ⟨"cn.preamble.improveAgriculturalProduction"⟩
    | PUNCT "。"

  | S paragraph6.sentence6 source "6[6]"
    | S
      | NOUN "教育、科学、文化等事业" .nsubj => model educationScienceCulture : ObjectId := ⟨"cn.preamble.educationScienceCultureUndertakings"⟩
      | VERB
        | VERB "有" => model experienceDevelopment : ObjectId := ⟨"cn.preamble.experienceEducationScienceCultureDevelopment"⟩
        | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
        | NOUN "很大的发展" .obj => model development : ObjectId := ⟨"cn.preamble.educationScienceCultureDevelopment"⟩
    | PUNCT "，"
    | S .conj
      | NOUN "社会主义思想教育" .nsubj => model ideologicalEducation : ObjectId := ⟨"cn.preamble.socialistIdeologicalEducation"⟩
      | VERB
        | VERB "取得" => model achieveEducationEffect : ObjectId := ⟨"cn.preamble.achieveSocialistIdeologicalEducationEffect"⟩
        | PART "了" .aux => model perfective2 : Aspect.ViewpointType := .perfective
        | NOUN "明显的成效" .obj => model outcome : ObjectId := ⟨"cn.preamble.socialistIdeologicalEducationOutcome"⟩
    | PUNCT "。"

  | S paragraph6.sentence7 source "6[7]"
    | NOUN "广大人民的生活" .nsubj => model peopleLivingConditions : ObjectId := ⟨"cn.preamble.peoplesLivingConditions"⟩
    | VERB
      | VERB
        | VERB "有" => model experienceImprovement : ObjectId := ⟨"cn.preamble.experienceLivingConditionsImprovement"⟩
        | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
        | NOUN "较大的改善" .obj => model improvement : ObjectId := ⟨"cn.preamble.livingConditionsImprovement"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph06

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph06.preamble (.ordinary 0) 6
CNLAW-END-TESTS -/

import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph12
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph12sentence1_1982 source "12[1]" retained_from .enacted1982 through .amended2004
    | NOUN "中国革命和建设的成就" .nsubj => model nationalAchievements : ObjectId := ⟨"cn.preamble.revolutionConstructionAchievements"⟩
    | AUX "是" .cop
    | ADP .adjunction .obl
      | ADP "同"
      | NOUN .obl
        | NOUN .adjunction .nmod
          | NOUN "世界人民" => model worldPeople : ObjectId := ⟨"cn.preamble.worldPeople"⟩
          | PART "的" .case
        | NOUN "支持" => model worldSupport : ObjectId := ⟨"cn.preamble.supportFromWorldPeople"⟩
    | ADJ "分不开" => model inseparable : ObjectId := ⟨"cn.preamble.inseparableFromWorldSupport"⟩
    | PART "的"
    | PUNCT "。"

  | S paragraph12sentence1_2018 source "12[1]" retained_from .amended2018
    | NOUN "中国革命、建设、改革的成就" .nsubj => model nationalAchievements : ObjectId := ⟨"cn.preamble.revolutionConstructionReformAchievements"⟩
    | AUX "是" .cop
    | ADP .adjunction .obl
      | ADP "同"
      | NOUN .obl
        | NOUN .adjunction .nmod
          | NOUN "世界人民" => model worldPeople : ObjectId := ⟨"cn.preamble.worldPeople"⟩
          | PART "的" .case
        | NOUN "支持" => model worldSupport : ObjectId := ⟨"cn.preamble.supportFromWorldPeople"⟩
    | ADJ "分不开" => model inseparable : ObjectId := ⟨"cn.preamble.inseparableFromWorldSupport"⟩
    | PART "的"
    | PUNCT "。"

  | S paragraph12sentence2_1982 source "12[2]"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | PROPN "中国"
        | PART "的" .case
      | NOUN "前途" => model chinaFuture : ObjectId := ⟨"cn.preamble.chinaFuture"⟩
    | AUX "是" .cop
    | ADP .adjunction .obl
      | ADP "同"
      | NOUN .obl
        | NOUN .adjunction .nmod
          | NOUN "世界"
          | PART "的" .case
        | NOUN "前途" => model worldFuture : ObjectId := ⟨"cn.preamble.worldFuture"⟩
    | VERB
      | ADV "紧密地" .advmod
      | VERB "联系" => model connectFutures : ObjectId := ⟨"cn.preamble.connectChinaWorldFutures"⟩
      | NOUN "在一起" .obl
      | PART "的"
    | PUNCT "。"

  | S paragraph12sentence3_1982 source "12[3]" retained_from .enacted1982 through .amended2004
    | PROPN "中国" .nsubj => use_term paragraph5sentence1_1982.prcTerm as state
    | VERB
      | VERB
        | VERB "坚持" => model maintainIndependentForeignPolicy : ObjectId := ⟨"cn.preamble.maintainIndependentForeignPolicy"⟩
        | NOUN "独立自主的对外政策" .obj => model independentForeignPolicy : ObjectId := ⟨"cn.preamble.independentForeignPolicy"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "坚持" => model maintainFivePrinciples : ObjectId := ⟨"cn.preamble.maintainFivePrinciples"⟩
        | NOUN "互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则" .obj => model peacefulCoexistence : ObjectId := ⟨"cn.preamble.fivePrinciplesPeacefulCoexistence"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "发展" => model developForeignRelationsExchange : ObjectId := ⟨"cn.preamble.developForeignRelationsExchange"⟩
        | NOUN "同各国的外交关系和经济、文化的交流" .obj => model foreignExchange : ObjectId := ⟨"cn.preamble.foreignRelationsCulturalEconomicExchange"⟩
      | PUNCT "；"
      | VERB .conj
        | VERB "坚持" => model continueOpposition : ObjectId := ⟨"cn.preamble.maintainOppositionToImperialismHegemonyColonialism"⟩
        | VERB "反对" .xcomp => model opposeImperialismHegemonyColonialism : ObjectId := ⟨"cn.preamble.opposeImperialismHegemonyColonialism"⟩
        | NOUN "帝国主义、霸权主义、殖民主义" .obj => model opposedIdeologies : ObjectId := ⟨"cn.preamble.imperialismHegemonyColonialism"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "加强" => model strengthenInternationalSolidarity : ObjectId := ⟨"cn.preamble.strengthenInternationalSolidarity"⟩
        | NOUN "同世界各国人民的团结" .obj => model internationalSolidarity : ObjectId := ⟨"cn.preamble.internationalSolidarity"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "支持" => model supportSelfDeterminationStruggle : ObjectId := ⟨"cn.preamble.supportSelfDeterminationStruggle"⟩
        | NOUN "被压迫民族和发展中国家争取和维护民族独立、发展民族经济的正义斗争" .obj => model supportedStruggle : ObjectId := ⟨"cn.preamble.selfDeterminationEconomicDevelopmentStruggle"⟩
      | PUNCT "，"
      | VERB .conj
        | NOUN "为维护世界和平和促进人类进步事业" .obl => model peaceProgressGoals : ObjectId := ⟨"cn.preamble.worldPeaceHumanProgressGoals"⟩
        | CCONJ "而"
        | VERB "努力" => model striveForGoals : ObjectId := ⟨"cn.preamble.striveForWorldPeaceHumanProgress"⟩
    | PUNCT "。"

  | S paragraph12sentence3_2018 source "12[3]" retained_from .amended2018
    | PROPN "中国" .nsubj => use_term paragraph5sentence1_1982.prcTerm as state
    | VERB
      | VERB
        | VERB "坚持" => model maintainIndependentForeignPolicy : ObjectId := ⟨"cn.preamble.maintainIndependentForeignPolicy"⟩
        | NOUN "独立自主的对外政策" .obj => model independentForeignPolicy : ObjectId := ⟨"cn.preamble.independentForeignPolicy"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "坚持" => model maintainFivePrinciples : ObjectId := ⟨"cn.preamble.maintainFivePrinciples"⟩
        | NOUN "互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则" .obj => model peacefulCoexistence : ObjectId := ⟨"cn.preamble.fivePrinciplesPeacefulCoexistence"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "坚持" => model maintainPeacefulDevelopmentRoad : ObjectId := ⟨"cn.preamble.maintainPeacefulDevelopmentRoad"⟩
        | NOUN "和平发展道路" .obj => model peacefulDevelopmentRoad : ObjectId := ⟨"cn.preamble.peacefulDevelopmentRoad"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "坚持" => model maintainMutualBenefitOpening : ObjectId := ⟨"cn.preamble.maintainMutualBenefitOpening"⟩
        | NOUN "互利共赢开放战略" .obj => model mutualBenefitOpening : ObjectId := ⟨"cn.preamble.mutualBenefitOpening"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "发展" => model developForeignRelationsExchange : ObjectId := ⟨"cn.preamble.developForeignRelationsExchange"⟩
        | NOUN "同各国的外交关系和经济、文化交流" .obj => model foreignExchange : ObjectId := ⟨"cn.preamble.foreignRelationsCulturalEconomicExchange"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "推动" => model promoteSharedFutureCommunity : ObjectId := ⟨"cn.preamble.promoteSharedFutureCommunity"⟩
        | NOUN "构建人类命运共同体" .obj => model humanCommunity : ObjectId := ⟨"cn.preamble.buildingSharedFutureCommunity"⟩
      | PUNCT "；"
      | VERB .conj
        | VERB "坚持" => model continueOpposition : ObjectId := ⟨"cn.preamble.maintainOppositionToImperialismHegemonyColonialism"⟩
        | VERB "反对" .xcomp => model opposeImperialismHegemonyColonialism : ObjectId := ⟨"cn.preamble.opposeImperialismHegemonyColonialism"⟩
        | NOUN "帝国主义、霸权主义、殖民主义" .obj => model opposedIdeologies : ObjectId := ⟨"cn.preamble.imperialismHegemonyColonialism"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "加强" => model strengthenInternationalSolidarity : ObjectId := ⟨"cn.preamble.strengthenInternationalSolidarity"⟩
        | NOUN "同世界各国人民的团结" .obj => model internationalSolidarity : ObjectId := ⟨"cn.preamble.internationalSolidarity"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "支持" => model supportSelfDeterminationStruggle : ObjectId := ⟨"cn.preamble.supportSelfDeterminationStruggle"⟩
        | NOUN "被压迫民族和发展中国家争取和维护民族独立、发展民族经济的正义斗争" .obj => model supportedStruggle : ObjectId := ⟨"cn.preamble.selfDeterminationEconomicDevelopmentStruggle"⟩
      | PUNCT "，"
      | VERB .conj
        | NOUN "为维护世界和平和促进人类进步事业" .obl => model peaceProgressGoals : ObjectId := ⟨"cn.preamble.worldPeaceHumanProgressGoals"⟩
        | CCONJ "而"
        | VERB "努力" => model striveForGoals : ObjectId := ⟨"cn.preamble.striveForWorldPeaceHumanProgress"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph12

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«012-InternationalRelations»

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph12.preamble (.ordinary 0) 12
CNLAW-END-TESTS -/

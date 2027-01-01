import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph07
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph7.sentence1 source "7[1]" retained_from .enacted1982 through .amended1993
    | NOUN .nsubj
      | NOUN "中国新民主主义革命的胜利" => model victory : ObjectId := ⟨"cn.preamble.newDemocraticVictory"⟩
      | CCONJ "和"
      | NOUN "社会主义事业的成就" .conj => model socialistAchievements : ObjectId := ⟨"cn.preamble.socialistUndertakingsAchievements"⟩
    | PUNCT "，"
    | ADV "都" .advmod => model both : CnLaw.LegalModel.ScopeQuantifier := .universal
    | AUX "是" .cop
    | S
      | PROPN "中国共产党" .nsubj => use_term preamble.paragraph5.sentence1.cpcTerm as party
      | VERB
        | VERB "领导" => model leadPeoples : ObjectId := ⟨"cn.preamble.leadChineseEthnicPeoples"⟩
        | NOUN "中国各族人民" .obj => use_term preamble.paragraph1.sentence2.chineseEthnicPeoplesTerm as ethnicPeoples
      | PUNCT "，"
      | NOUN "在马克思列宁主义、毛泽东思想的指引下" .obl => model historicalGuidance : ObjectId := ⟨"cn.preamble.marxMaoHistoricalGuidance"⟩
      | PUNCT "，"
      | VERB
        | VERB
          | VERB "坚持" => model persistTruth : ObjectId := ⟨"cn.preamble.persistTruth"⟩
          | NOUN "真理" .obj => model truth : ObjectId := ⟨"cn.preamble.truthInHistoricalNarrative"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "修正" => model correctErrors : ObjectId := ⟨"cn.preamble.correctErrors"⟩
          | NOUN "错误" .obj => model errors : ObjectId := ⟨"cn.preamble.errorsInHistoricalNarrative"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "战胜" => model overcomeDifficulties : ObjectId := ⟨"cn.preamble.overcomeDifficulties"⟩
          | NOUN "许多艰难险阻" .obj => model difficulties : ObjectId := ⟨"cn.preamble.historicDifficulties"⟩
      | CCONJ "而" => model resultLink : Clause.Linking := .result
      | VERB "取得" => model achieve : ObjectId := ⟨"cn.preamble.achieveHistoricVictoryAndResults"⟩
      | PART "的" .discourse
    | PUNCT "。"

  | S paragraph7.sentence1 source "7[1]" retained_from .amended1999
    | NOUN .nsubj
      | NOUN "中国新民主主义革命的胜利" => model victory : ObjectId := ⟨"cn.preamble.newDemocraticVictory"⟩
      | CCONJ "和"
      | NOUN "社会主义事业的成就" .conj => model socialistAchievements : ObjectId := ⟨"cn.preamble.socialistUndertakingsAchievements"⟩
    | PUNCT "，"
    | AUX "是" .cop
    | S
      | PROPN "中国共产党" .nsubj => use_term preamble.paragraph5.sentence1.cpcTerm as party
      | VERB
        | VERB "领导" => model leadPeoples : ObjectId := ⟨"cn.preamble.leadChineseEthnicPeoples"⟩
        | NOUN "中国各族人民" .obj => use_term preamble.paragraph1.sentence2.chineseEthnicPeoplesTerm as ethnicPeoples
      | PUNCT "，"
      | NOUN "在马克思列宁主义、毛泽东思想的指引下" .obl => model historicalGuidance : ObjectId := ⟨"cn.preamble.marxMaoHistoricalGuidance"⟩
      | PUNCT "，"
      | VERB
        | VERB
          | VERB "坚持" => model persistTruth : ObjectId := ⟨"cn.preamble.persistTruth"⟩
          | NOUN "真理" .obj => model truth : ObjectId := ⟨"cn.preamble.truthInHistoricalNarrative"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "修正" => model correctErrors : ObjectId := ⟨"cn.preamble.correctErrors"⟩
          | NOUN "错误" .obj => model errors : ObjectId := ⟨"cn.preamble.errorsInHistoricalNarrative"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "战胜" => model overcomeDifficulties : ObjectId := ⟨"cn.preamble.overcomeDifficulties"⟩
          | NOUN "许多艰难险阻" .obj => model difficulties : ObjectId := ⟨"cn.preamble.historicDifficulties"⟩
      | CCONJ "而" => model resultLink : Clause.Linking := .result
      | VERB "取得" => model achieve : ObjectId := ⟨"cn.preamble.achieveHistoricVictoryAndResults"⟩
      | PART "的" .discourse
    | PUNCT "。"

  | S paragraph7.sentence2 source "7[2]" retained_from .enacted1982 through .amended1988
    | NOUN "今后" .obl =>
        model futureRelation : Tense.Connective.Relation := .after =>
          model perspective : ReferentConstraint := .discoursePerspective
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "国家" => use_term preamble.paragraph5.sentence1.prcTerm as state
        | PART "的" .case
      | ADJ "根本" .amod => model fundamentalTaskQualifier : ObjectId := ⟨"cn.preamble.fundamentalTaskQualifier"⟩
      | NOUN "任务" => model fundamentalTask : ObjectId := ⟨"cn.preamble.nationalFundamentalTask"⟩
    | AUX "是" .cop
    | S
      | VERB
        | VERB "集中" => model concentrateEffort : ObjectId := ⟨"cn.preamble.concentrateModernizationEfforts"⟩
        | NOUN "力量" .obj => model effort : ObjectId := ⟨"cn.preamble.modernizationEffort"⟩
        | VERB "进行" .xcomp => model conductModernization : ObjectId := ⟨"cn.preamble.conductModernization"⟩
        | NOUN "社会主义现代化建设" .obj => model modernization : ObjectId := ⟨"cn.preamble.socialistModernization"⟩
    | PUNCT "。"

  | S paragraph7.sentence2 source "7[2]" retained_from .amended1993 through .amended1993
    | PRON "我国" .nsubj => use_term preamble.paragraph5.sentence1.prcTerm as state
    | VERB
      | ADV "正" .advmod => model imperfective1 : Aspect.ViewpointType := .imperfective
      | VERB "处于" => model beInInitialStage : ObjectId := ⟨"cn.preamble.beInInitialStage"⟩
      | NOUN "社会主义初级阶段" .obl => model initialStage : ObjectId := ⟨"cn.preamble.socialismInitialStage"⟩
    | PUNCT "。"

  | S paragraph7.sentence2 source "7[2]" retained_from .amended1999
    | PRON "我国" .nsubj => use_term preamble.paragraph5.sentence1.prcTerm as state
    | VERB
      | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
      | ADV "长期" .advmod => model extendedDuration : LexicalPredicateModifier := .extendedDuration
      | VERB "处于" => model beInInitialStage : ObjectId := ⟨"cn.preamble.beInInitialStage"⟩
      | NOUN "社会主义初级阶段" .obl => model initialStage : ObjectId := ⟨"cn.preamble.socialismInitialStage"⟩
    | PUNCT "。"

  | S paragraph7.sentence3 source "7[3]" retained_from .enacted1982 through .amended1988
    | NOUN "中国各族人民" .nsubj => use_term preamble.paragraph1.sentence2.chineseEthnicPeoplesTerm as ethnicPeoples
    | VERB
      | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
      | ADV "继续" .advmod => model continuation1 : Aspect.Phasal := .continuation
      | ADP .adjunction .obl
        | ADP "在"
        | NOUN .obl
          | PROPN "中国共产党" .nmod => use_term preamble.paragraph5.sentence1.cpcTerm as party
          | NOUN "领导" => model partyLeadership : ObjectId := ⟨"cn.preamble.partyLeadership"⟩
        | ADP "下" .case
      | PUNCT "，"
      | ADP .adjunction .obl
        | ADP "在"
        | NOUN "马克思列宁主义、毛泽东思想指引" .obl => model guidance : ObjectId := ⟨"cn.preamble.marxMaoPolicyGuidance"⟩
        | ADP "下" .case
      | PUNCT "，"
      | VERB
        | VERB
          | VERB "坚持" => model maintainRegime : ObjectId := ⟨"cn.preamble.maintainRegime"⟩
          | NOUN "人民民主专政" .obj => use_term preamble.paragraph6.sentence3.peoplesDemocraticDictatorshipTerm as regime
        | PUNCT "，"
        | VERB .conj
          | VERB "坚持" => model maintainSocialistRoad : ObjectId := ⟨"cn.preamble.maintainSocialistRoad"⟩
          | NOUN "社会主义道路" .obj => model socialistRoad : ObjectId := ⟨"cn.preamble.socialistRoad"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "不断" .advmod => model persistentProgression : LexicalPredicateModifier := .persistentProgression
          | VERB "完善" => model improveSocialistInstitutions : ObjectId := ⟨"cn.preamble.improveSocialistInstitutions"⟩
          | NOUN "社会主义的各项制度" .obj => model socialistInstitutions : ObjectId := ⟨"cn.preamble.socialistInstitutions"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "发展" => model developSocialistDemocracy : ObjectId := ⟨"cn.preamble.developSocialistDemocracy"⟩
          | NOUN "社会主义民主" .obj => model socialistDemocracy : ObjectId := ⟨"cn.preamble.socialistDemocracy"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "健全" => model strengthenSocialistLegalSystem : ObjectId := ⟨"cn.preamble.strengthenSocialistLegalSystem"⟩
          | NOUN "社会主义法制" .obj => model socialistLegalSystem : ObjectId := ⟨"cn.preamble.socialistLegalSystem"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "自力更生" => model selfReliance : ObjectId := ⟨"cn.preamble.selfReliance"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "艰苦奋斗" => model hardWork : ObjectId := ⟨"cn.preamble.hardWork"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "逐步" .advmod => model stagedChange : LexicalPredicateModifier := .stagedChange
          | VERB "实现" => model realizeSectorModernization : ObjectId := ⟨"cn.preamble.realizeSectorModernization"⟩
          | NOUN .obj model sectorModernization : ObjectId := ⟨"cn.preamble.fourSectorModernization"⟩
            | NOUN .adjunction .nmod
              | NOUN
                | NOUN "工业" => use_term preamble.paragraph6.sentence5.industryTerm as industry
                | PUNCT "、"
                | NOUN "农业" .conj => use_term preamble.paragraph6.sentence5.agricultureTerm as agriculture
                | PUNCT "、"
                | NOUN "国防" .conj => use_term preamble.plaHistory.nationalDefenseTerm as defense
                | CCONJ "和"
                | NOUN "科学技术" .conj export_term scienceTechnologyTerm => model scienceTechnology : ObjectId := ⟨"cn.domain.scienceTechnology"⟩
              | PART "的" .case
            | NOUN "现代化"
        | PUNCT "，"
        | VERB .conj
          | ADP .adjunction .obl
            | ADP "把"
            | PRON "我国" .obl => use_term preamble.paragraph5.sentence1.prcTerm as state
          | VERB "建设" => model constructGoal : ObjectId := ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩
          | VERB "成为" .xcomp => model becomeGoal : ObjectId := ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩
          | NOUN "高度文明、高度民主的社会主义国家" => model developmentGoal : ObjectId := ⟨"cn.preamble.highCivilizationDemocracyGoal"⟩
    | PUNCT "。"

  | S paragraph7.sentence3 source "7[3]" retained_from .amended1993 through .amended1993
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "国家" => use_term preamble.paragraph5.sentence1.prcTerm as state
        | PART "的" .case
      | ADJ "根本" .amod => model fundamentalTaskQualifier : ObjectId := ⟨"cn.preamble.fundamentalTaskQualifier"⟩
      | NOUN "任务" => model fundamentalTask : ObjectId := ⟨"cn.preamble.nationalFundamentalTask"⟩
    | AUX "是" .cop
    | S
      | PUNCT "，"
      | NOUN "根据建设有中国特色社会主义的理论" .obl => model policyBasis : ObjectId := ⟨"cn.preamble.theoryOfBuildingSocialismChineseCharacteristics"⟩
      | PUNCT "，"
      | VERB
        | VERB "集中" => model concentrateEffort : ObjectId := ⟨"cn.preamble.concentrateModernizationEfforts"⟩
        | NOUN "力量" .obj => model effort : ObjectId := ⟨"cn.preamble.modernizationEffort"⟩
        | VERB "进行" .xcomp => model conductModernization : ObjectId := ⟨"cn.preamble.conductModernization"⟩
        | NOUN "社会主义现代化建设" .obj => model modernization : ObjectId := ⟨"cn.preamble.socialistModernization"⟩
    | PUNCT "。"

  | S paragraph7.sentence3 source "7[3]" retained_from .amended1999 through .amended1999
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "国家" => use_term preamble.paragraph5.sentence1.prcTerm as state
        | PART "的" .case
      | ADJ "根本" .amod => model fundamentalTaskQualifier : ObjectId := ⟨"cn.preamble.fundamentalTaskQualifier"⟩
      | NOUN "任务" => model fundamentalTask : ObjectId := ⟨"cn.preamble.nationalFundamentalTask"⟩
    | AUX "是" .cop
    | S
      | PUNCT "，"
      | NOUN "沿着建设有中国特色社会主义的道路" .obl => model policyBasis : ObjectId := ⟨"cn.preamble.roadOfBuildingSocialismChineseCharacteristics"⟩
      | PUNCT "，"
      | VERB
        | VERB "集中" => model concentrateEffort : ObjectId := ⟨"cn.preamble.concentrateModernizationEfforts"⟩
        | NOUN "力量" .obj => model effort : ObjectId := ⟨"cn.preamble.modernizationEffort"⟩
        | VERB "进行" .xcomp => model conductModernization : ObjectId := ⟨"cn.preamble.conductModernization"⟩
        | NOUN "社会主义现代化建设" .obj => model modernization : ObjectId := ⟨"cn.preamble.socialistModernization"⟩
    | PUNCT "。"

  | S paragraph7.sentence3 source "7[3]" retained_from .amended2004
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "国家" => use_term preamble.paragraph5.sentence1.prcTerm as state
        | PART "的" .case
      | ADJ "根本" .amod => model fundamentalTaskQualifier : ObjectId := ⟨"cn.preamble.fundamentalTaskQualifier"⟩
      | NOUN "任务" => model fundamentalTask : ObjectId := ⟨"cn.preamble.nationalFundamentalTask"⟩
    | AUX "是" .cop
    | S
      | PUNCT "，"
      | NOUN "沿着中国特色社会主义道路" .obl => model policyBasis : ObjectId := ⟨"cn.preamble.socialismChineseCharacteristicsRoad"⟩
      | PUNCT "，"
      | VERB
        | VERB "集中" => model concentrateEffort : ObjectId := ⟨"cn.preamble.concentrateModernizationEfforts"⟩
        | NOUN "力量" .obj => model effort : ObjectId := ⟨"cn.preamble.modernizationEffort"⟩
        | VERB "进行" .xcomp => model conductModernization : ObjectId := ⟨"cn.preamble.conductModernization"⟩
        | NOUN "社会主义现代化建设" .obj => model modernization : ObjectId := ⟨"cn.preamble.socialistModernization"⟩
    | PUNCT "。"

  | S paragraph7.sentence4 source "7[4]" retained_from .amended1993 through .amended1993
    | NOUN "中国各族人民" .nsubj => use_term preamble.paragraph1.sentence2.chineseEthnicPeoplesTerm as ethnicPeoples
    | VERB
      | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
      | ADV "继续" .advmod => model continuation1 : Aspect.Phasal := .continuation
      | ADP .adjunction .obl
        | ADP "在"
        | NOUN .obl
          | PROPN "中国共产党" .nmod => use_term preamble.paragraph5.sentence1.cpcTerm as party
          | NOUN "领导" => model partyLeadership : ObjectId := ⟨"cn.preamble.partyLeadership"⟩
        | ADP "下" .case
      | PUNCT "，"
      | ADP .adjunction .obl
        | ADP "在"
        | NOUN "马克思列宁主义、毛泽东思想指引" .obl => model guidance : ObjectId := ⟨"cn.preamble.marxMaoPolicyGuidance"⟩
        | ADP "下" .case
      | PUNCT "，"
      | VERB
        | VERB
          | VERB "坚持" => model maintainRegime : ObjectId := ⟨"cn.preamble.maintainRegime"⟩
          | NOUN "人民民主专政" .obj => use_term preamble.paragraph6.sentence3.peoplesDemocraticDictatorshipTerm as regime
        | PUNCT "，"
        | VERB .conj
          | VERB "坚持" => model maintainSocialistRoad : ObjectId := ⟨"cn.preamble.maintainSocialistRoad"⟩
          | NOUN "社会主义道路" .obj => model socialistRoad : ObjectId := ⟨"cn.preamble.socialistRoad"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "坚持" => model maintainReformOpening : ObjectId := ⟨"cn.preamble.maintainReformOpening"⟩
          | NOUN "改革开放" .obj => model reformOpening : ObjectId := ⟨"cn.preamble.reformOpening"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "不断" .advmod => model persistentProgression : LexicalPredicateModifier := .persistentProgression
          | VERB "完善" => model improveSocialistInstitutions : ObjectId := ⟨"cn.preamble.improveSocialistInstitutions"⟩
          | NOUN "社会主义的各项制度" .obj => model socialistInstitutions : ObjectId := ⟨"cn.preamble.socialistInstitutions"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "发展" => model developSocialistDemocracy : ObjectId := ⟨"cn.preamble.developSocialistDemocracy"⟩
          | NOUN "社会主义民主" .obj => model socialistDemocracy : ObjectId := ⟨"cn.preamble.socialistDemocracy"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "健全" => model strengthenSocialistLegalSystem : ObjectId := ⟨"cn.preamble.strengthenSocialistLegalSystem"⟩
          | NOUN "社会主义法制" .obj => model socialistLegalSystem : ObjectId := ⟨"cn.preamble.socialistLegalSystem"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "自力更生" => model selfReliance : ObjectId := ⟨"cn.preamble.selfReliance"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "艰苦奋斗" => model hardWork : ObjectId := ⟨"cn.preamble.hardWork"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "逐步" .advmod => model stagedChange : LexicalPredicateModifier := .stagedChange
          | VERB "实现" => model realizeSectorModernization : ObjectId := ⟨"cn.preamble.realizeSectorModernization"⟩
          | NOUN .obj model sectorModernization : ObjectId := ⟨"cn.preamble.fourSectorModernization"⟩
            | NOUN .adjunction .nmod
              | NOUN
                | NOUN "工业" => use_term preamble.paragraph6.sentence5.industryTerm as industry
                | PUNCT "、"
                | NOUN "农业" .conj => use_term preamble.paragraph6.sentence5.agricultureTerm as agriculture
                | PUNCT "、"
                | NOUN "国防" .conj => use_term preamble.plaHistory.nationalDefenseTerm as defense
                | CCONJ "和"
                | NOUN "科学技术" .conj export_term _root_.paragraph7.sentence3.scienceTechnologyTerm => model scienceTechnology : ObjectId := ⟨"cn.domain.scienceTechnology"⟩
              | PART "的" .case
            | NOUN "现代化"
        | PUNCT "，"
        | VERB .conj
          | ADP .adjunction .obl
            | ADP "把"
            | PRON "我国" .obl => use_term preamble.paragraph5.sentence1.prcTerm as state
          | VERB "建设" => model constructGoal : ObjectId := ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩
          | VERB "成为" .xcomp => model becomeGoal : ObjectId := ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩
          | NOUN "富强、民主、文明的社会主义国家" => model developmentGoal : ObjectId := ⟨"cn.preamble.prosperousDemocraticCivilizedGoal"⟩
    | PUNCT "。"

  | S paragraph7.sentence4 source "7[4]" retained_from .amended1999 through .amended1999
    | NOUN "中国各族人民" .nsubj => use_term preamble.paragraph1.sentence2.chineseEthnicPeoplesTerm as ethnicPeoples
    | VERB
      | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
      | ADV "继续" .advmod => model continuation1 : Aspect.Phasal := .continuation
      | ADP .adjunction .obl
        | ADP "在"
        | NOUN .obl
          | PROPN "中国共产党" .nmod => use_term preamble.paragraph5.sentence1.cpcTerm as party
          | NOUN "领导" => model partyLeadership : ObjectId := ⟨"cn.preamble.partyLeadership"⟩
        | ADP "下" .case
      | PUNCT "，"
      | ADP .adjunction .obl
        | ADP "在"
        | NOUN "马克思列宁主义、毛泽东思想、邓小平理论指引" .obl => model guidance : ObjectId := ⟨"cn.preamble.marxMaoDengPolicyGuidance"⟩
        | ADP "下" .case
      | PUNCT "，"
      | VERB
        | VERB
          | VERB "坚持" => model maintainRegime : ObjectId := ⟨"cn.preamble.maintainRegime"⟩
          | NOUN "人民民主专政" .obj => use_term preamble.paragraph6.sentence3.peoplesDemocraticDictatorshipTerm as regime
        | PUNCT "，"
        | VERB .conj
          | VERB "坚持" => model maintainSocialistRoad : ObjectId := ⟨"cn.preamble.maintainSocialistRoad"⟩
          | NOUN "社会主义道路" .obj => model socialistRoad : ObjectId := ⟨"cn.preamble.socialistRoad"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "坚持" => model maintainReformOpening : ObjectId := ⟨"cn.preamble.maintainReformOpening"⟩
          | NOUN "改革开放" .obj => model reformOpening : ObjectId := ⟨"cn.preamble.reformOpening"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "不断" .advmod => model persistentProgression : LexicalPredicateModifier := .persistentProgression
          | VERB "完善" => model improveSocialistInstitutions : ObjectId := ⟨"cn.preamble.improveSocialistInstitutions"⟩
          | NOUN "社会主义的各项制度" .obj => model socialistInstitutions : ObjectId := ⟨"cn.preamble.socialistInstitutions"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "发展" => model developSocialistMarketEconomy : ObjectId := ⟨"cn.preamble.developSocialistMarketEconomy"⟩
          | NOUN "社会主义市场经济" .obj export_term marketEconomyTerm => model marketEconomy := CnLaw.Semantics.Constitution.EconomicOrder.establishSystem.market
        | PUNCT "，"
        | VERB .conj
          | VERB "发展" => model developSocialistDemocracy : ObjectId := ⟨"cn.preamble.developSocialistDemocracy"⟩
          | NOUN "社会主义民主" .obj => model socialistDemocracy : ObjectId := ⟨"cn.preamble.socialistDemocracy"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "健全" => model strengthenSocialistLegalSystem : ObjectId := ⟨"cn.preamble.strengthenSocialistLegalSystem"⟩
          | NOUN "社会主义法制" .obj => model socialistLegalSystem : ObjectId := ⟨"cn.preamble.socialistLegalSystem"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "自力更生" => model selfReliance : ObjectId := ⟨"cn.preamble.selfReliance"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "艰苦奋斗" => model hardWork : ObjectId := ⟨"cn.preamble.hardWork"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "逐步" .advmod => model stagedChange : LexicalPredicateModifier := .stagedChange
          | VERB "实现" => model realizeSectorModernization : ObjectId := ⟨"cn.preamble.realizeSectorModernization"⟩
          | NOUN .obj model sectorModernization : ObjectId := ⟨"cn.preamble.fourSectorModernization"⟩
            | NOUN .adjunction .nmod
              | NOUN
                | NOUN "工业" => use_term preamble.paragraph6.sentence5.industryTerm as industry
                | PUNCT "、"
                | NOUN "农业" .conj => use_term preamble.paragraph6.sentence5.agricultureTerm as agriculture
                | PUNCT "、"
                | NOUN "国防" .conj => use_term preamble.plaHistory.nationalDefenseTerm as defense
                | CCONJ "和"
                | NOUN "科学技术" .conj export_term _root_.paragraph7.sentence3.scienceTechnologyTerm => model scienceTechnology : ObjectId := ⟨"cn.domain.scienceTechnology"⟩
              | PART "的" .case
            | NOUN "现代化"
        | PUNCT "，"
        | VERB .conj
          | ADP .adjunction .obl
            | ADP "把"
            | PRON "我国" .obl => use_term preamble.paragraph5.sentence1.prcTerm as state
          | VERB "建设" => model constructGoal : ObjectId := ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩
          | VERB "成为" .xcomp => model becomeGoal : ObjectId := ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩
          | NOUN "富强、民主、文明的社会主义国家" => model developmentGoal : ObjectId := ⟨"cn.preamble.prosperousDemocraticCivilizedGoal"⟩
    | PUNCT "。"

  | S paragraph7.sentence4 source "7[4]" retained_from .amended2004 through .amended2004
    | NOUN "中国各族人民" .nsubj => use_term preamble.paragraph1.sentence2.chineseEthnicPeoplesTerm as ethnicPeoples
    | VERB
      | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
      | ADV "继续" .advmod => model continuation1 : Aspect.Phasal := .continuation
      | ADP .adjunction .obl
        | ADP "在"
        | NOUN .obl
          | PROPN "中国共产党" .nmod => use_term preamble.paragraph5.sentence1.cpcTerm as party
          | NOUN "领导" => model partyLeadership : ObjectId := ⟨"cn.preamble.partyLeadership"⟩
        | ADP "下" .case
      | PUNCT "，"
      | ADP .adjunction .obl
        | ADP "在"
        | NOUN "马克思列宁主义、毛泽东思想、邓小平理论和“三个代表”重要思想指引" .obl => model guidance : ObjectId := ⟨"cn.preamble.marxMaoDengThreeRepresentsPolicyGuidance"⟩
        | ADP "下" .case
      | PUNCT "，"
      | VERB
        | VERB
          | VERB "坚持" => model maintainRegime : ObjectId := ⟨"cn.preamble.maintainRegime"⟩
          | NOUN "人民民主专政" .obj => use_term preamble.paragraph6.sentence3.peoplesDemocraticDictatorshipTerm as regime
        | PUNCT "，"
        | VERB .conj
          | VERB "坚持" => model maintainSocialistRoad : ObjectId := ⟨"cn.preamble.maintainSocialistRoad"⟩
          | NOUN "社会主义道路" .obj => model socialistRoad : ObjectId := ⟨"cn.preamble.socialistRoad"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "坚持" => model maintainReformOpening : ObjectId := ⟨"cn.preamble.maintainReformOpening"⟩
          | NOUN "改革开放" .obj => model reformOpening : ObjectId := ⟨"cn.preamble.reformOpening"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "不断" .advmod => model persistentProgression : LexicalPredicateModifier := .persistentProgression
          | VERB "完善" => model improveSocialistInstitutions : ObjectId := ⟨"cn.preamble.improveSocialistInstitutions"⟩
          | NOUN "社会主义的各项制度" .obj => model socialistInstitutions : ObjectId := ⟨"cn.preamble.socialistInstitutions"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "发展" => model developSocialistMarketEconomy : ObjectId := ⟨"cn.preamble.developSocialistMarketEconomy"⟩
          | NOUN "社会主义市场经济" .obj => model marketEconomy := CnLaw.Semantics.Constitution.EconomicOrder.establishSystem.market
        | PUNCT "，"
        | VERB .conj
          | VERB "发展" => model developSocialistDemocracy : ObjectId := ⟨"cn.preamble.developSocialistDemocracy"⟩
          | NOUN "社会主义民主" .obj => model socialistDemocracy : ObjectId := ⟨"cn.preamble.socialistDemocracy"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "健全" => model strengthenSocialistLegalSystem : ObjectId := ⟨"cn.preamble.strengthenSocialistLegalSystem"⟩
          | NOUN "社会主义法制" .obj => model socialistLegalSystem : ObjectId := ⟨"cn.preamble.socialistLegalSystem"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "自力更生" => model selfReliance : ObjectId := ⟨"cn.preamble.selfReliance"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "艰苦奋斗" => model hardWork : ObjectId := ⟨"cn.preamble.hardWork"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "逐步" .advmod => model stagedChange : LexicalPredicateModifier := .stagedChange
          | VERB "实现" => model realizeSectorModernization : ObjectId := ⟨"cn.preamble.realizeSectorModernization"⟩
          | NOUN .obj model sectorModernization : ObjectId := ⟨"cn.preamble.fourSectorModernization"⟩
            | NOUN .adjunction .nmod
              | NOUN
                | NOUN "工业" => use_term preamble.paragraph6.sentence5.industryTerm as industry
                | PUNCT "、"
                | NOUN "农业" .conj => use_term preamble.paragraph6.sentence5.agricultureTerm as agriculture
                | PUNCT "、"
                | NOUN "国防" .conj => use_term preamble.plaHistory.nationalDefenseTerm as defense
                | CCONJ "和"
                | NOUN "科学技术" .conj export_term _root_.paragraph7.sentence3.scienceTechnologyTerm => model scienceTechnology : ObjectId := ⟨"cn.domain.scienceTechnology"⟩
              | PART "的" .case
            | NOUN "现代化"
        | PUNCT "，"
        | VERB .conj
          | VERB "推动" => model promoteThreeCivilizations : ObjectId := ⟨"cn.preamble.promoteThreeCivilizations"⟩
          | NOUN "物质文明、政治文明和精神文明协调发展" .obj => model civilizationsCoordination : ObjectId := ⟨"cn.preamble.threeCivilizationsCoordination"⟩
        | PUNCT "，"
        | VERB .conj
          | ADP .adjunction .obl
            | ADP "把"
            | PRON "我国" .obl => use_term preamble.paragraph5.sentence1.prcTerm as state
          | VERB "建设" => model constructGoal : ObjectId := ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩
          | VERB "成为" .xcomp => model becomeGoal : ObjectId := ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩
          | NOUN "富强、民主、文明的社会主义国家" => model developmentGoal : ObjectId := ⟨"cn.preamble.prosperousDemocraticCivilizedGoal"⟩
    | PUNCT "。"

  | S paragraph7.sentence4 source "7[4]" retained_from .amended2018
    | NOUN "中国各族人民" .nsubj => use_term preamble.paragraph1.sentence2.chineseEthnicPeoplesTerm as ethnicPeoples
    | VERB
      | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
      | ADV "继续" .advmod => model continuation1 : Aspect.Phasal := .continuation
      | ADP .adjunction .obl
        | ADP "在"
        | NOUN .obl
          | PROPN "中国共产党" .nmod => use_term preamble.paragraph5.sentence1.cpcTerm as party
          | NOUN "领导" => model partyLeadership : ObjectId := ⟨"cn.preamble.partyLeadership"⟩
        | ADP "下" .case
      | PUNCT "，"
      | ADP .adjunction .obl
        | ADP "在"
        | NOUN "马克思列宁主义、毛泽东思想、邓小平理论、“三个代表”重要思想、科学发展观、习近平新时代中国特色社会主义思想指引" .obl => model guidance : ObjectId := ⟨"cn.preamble.marxMaoDengThreeRepresentsScientificDevelopmentXiPolicyGuidance"⟩
        | ADP "下" .case
      | PUNCT "，"
      | VERB
        | VERB
          | VERB "坚持" => model maintainRegime : ObjectId := ⟨"cn.preamble.maintainRegime"⟩
          | NOUN "人民民主专政" .obj => use_term preamble.paragraph6.sentence3.peoplesDemocraticDictatorshipTerm as regime
        | PUNCT "，"
        | VERB .conj
          | VERB "坚持" => model maintainSocialistRoad : ObjectId := ⟨"cn.preamble.maintainSocialistRoad"⟩
          | NOUN "社会主义道路" .obj => model socialistRoad : ObjectId := ⟨"cn.preamble.socialistRoad"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "坚持" => model maintainReformOpening : ObjectId := ⟨"cn.preamble.maintainReformOpening"⟩
          | NOUN "改革开放" .obj => model reformOpening : ObjectId := ⟨"cn.preamble.reformOpening"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "不断" .advmod => model persistentProgression : LexicalPredicateModifier := .persistentProgression
          | VERB "完善" => model improveSocialistInstitutions : ObjectId := ⟨"cn.preamble.improveSocialistInstitutions"⟩
          | NOUN "社会主义的各项制度" .obj => model socialistInstitutions : ObjectId := ⟨"cn.preamble.socialistInstitutions"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "发展" => model developSocialistMarketEconomy : ObjectId := ⟨"cn.preamble.developSocialistMarketEconomy"⟩
          | NOUN "社会主义市场经济" .obj => model marketEconomy := CnLaw.Semantics.Constitution.EconomicOrder.establishSystem.market
        | PUNCT "，"
        | VERB .conj
          | VERB "发展" => model developSocialistDemocracy : ObjectId := ⟨"cn.preamble.developSocialistDemocracy"⟩
          | NOUN "社会主义民主" .obj => model socialistDemocracy : ObjectId := ⟨"cn.preamble.socialistDemocracy"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "健全" => model strengthenSocialistRuleOfLaw : ObjectId := ⟨"cn.preamble.strengthenSocialistRuleOfLaw"⟩
          | NOUN "社会主义法治" .obj => model socialistRuleOfLaw : ObjectId := ⟨"cn.preamble.socialistRuleOfLaw"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "贯彻" => model implementNewDevelopmentConcept : ObjectId := ⟨"cn.preamble.implementNewDevelopmentConcept"⟩
          | NOUN "新发展理念" .obj => model newDevelopmentConcept : ObjectId := ⟨"cn.preamble.newDevelopmentConcept"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "自力更生" => model selfReliance : ObjectId := ⟨"cn.preamble.selfReliance"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "艰苦奋斗" => model hardWork : ObjectId := ⟨"cn.preamble.hardWork"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "逐步" .advmod => model stagedChange : LexicalPredicateModifier := .stagedChange
          | VERB "实现" => model realizeSectorModernization : ObjectId := ⟨"cn.preamble.realizeSectorModernization"⟩
          | NOUN .obj model sectorModernization : ObjectId := ⟨"cn.preamble.fourSectorModernization"⟩
            | NOUN .adjunction .nmod
              | NOUN
                | NOUN "工业" => use_term preamble.paragraph6.sentence5.industryTerm as industry
                | PUNCT "、"
                | NOUN "农业" .conj => use_term preamble.paragraph6.sentence5.agricultureTerm as agriculture
                | PUNCT "、"
                | NOUN "国防" .conj => use_term preamble.plaHistory.nationalDefenseTerm as defense
                | CCONJ "和"
                | NOUN "科学技术" .conj export_term _root_.paragraph7.sentence3.scienceTechnologyTerm => model scienceTechnology : ObjectId := ⟨"cn.domain.scienceTechnology"⟩
              | PART "的" .case
            | NOUN "现代化"
        | PUNCT "，"
        | VERB .conj
          | VERB "推动" => model promoteFiveCivilizations : ObjectId := ⟨"cn.preamble.promoteFiveCivilizations"⟩
          | NOUN "物质文明、政治文明、精神文明、社会文明、生态文明协调发展" .obj => model civilizationsCoordination : ObjectId := ⟨"cn.preamble.fiveCivilizationsCoordination"⟩
        | PUNCT "，"
        | VERB .conj
          | ADP .adjunction .obl
            | ADP "把"
            | PRON "我国" .obl => use_term preamble.paragraph5.sentence1.prcTerm as state
          | VERB "建设" => model constructGoal : ObjectId := ⟨"cn.preamble.constructSocialistDevelopmentGoal"⟩
          | VERB "成为" .xcomp => model becomeGoal : ObjectId := ⟨"cn.preamble.becomeSocialistDevelopmentGoal"⟩
          | NOUN "富强民主文明和谐美丽的社会主义现代化强国" => model developmentGoal : ObjectId := ⟨"cn.preamble.modernPowerGoal"⟩
        | PUNCT "，"
        | VERB .conj
          | VERB "实现" => model realizeNationalRejuvenation : ObjectId := ⟨"cn.preamble.realizeNationalRejuvenation"⟩
          | NOUN "中华民族伟大复兴" .obj => model nationalRejuvenation : ObjectId := ⟨"cn.preamble.nationalRejuvenation"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph07

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«0-Preamble».«007-FundamentalTasks»

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph07.preamble (.ordinary 0) 7
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

-- The achievement clauses and actual task clauses are clausal copular
-- complements, not nominal class assertions. No independent action is
-- inferred for the entire coordinated historical narrative.
#guard (show Option Bool from do
  let article := Preamble.Paragraph07.preamble
  let db ← (registryFor [article]).toOption
  for e in supportedEditions do
    let task := if [.enacted1982,.amended1988].contains e then `paragraph7.sentence2
      else `paragraph7.sentence3
    for name in [`paragraph7.sentence1,task] do
      let selected ← (db.atEdition (article.key name) e).toOption
      let root ← Cursor.at? selected (selected.record.tree.index.nodes.size - 1)
      let [content] ← root.copularContents.toOption | none
      let layout := content.layout
      let subject ← layout.subject
      guard (layout.kind == .clausal && layout.complement.node.row.grammar.category == .S &&
        layout.copula.spelling == "是" && layout.copula.modality.isNone &&
        subject.id != layout.complement.id && root.copularPredications.toOption.isNone)
      if name == `paragraph7.sentence1 then
        let inner ← layout.complement.role .nsubj
        guard (inner.id != subject.id && inner.spelling == "中国共产党")
      let times ← content.relativeEventTimes.toOption
      if name == task && [.enacted1982,.amended1988].contains e then
        let [time] := times | none
        let marker ← (query selected (name ++ `futureRelation)).toOption
        guard (time.governingScope.id == root.id && time.marker.id == marker.id &&
          time.reference.id == marker.id && marker.cursor.spelling == "今后" &&
          time.relation == .after && time.referencePredicates.isEmpty && time.preceding.isNone &&
          marker.cursor.objectReference.toOption.isNone && marker.cursor.modality.isNone)
      else guard times.isEmpty
  return true).getD false
CNLAW-END-TESTS -/

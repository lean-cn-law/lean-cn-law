import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph02
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph2.sentence1 source "2[1]" retained_from .enacted1982 through .amended1999
    | NOUN .obl
      | NUM "一八四〇" .nummod => model historicalNumber : CnLaw.Quantitative.OrdinalIndex := ⟨1840⟩
      | NOUN "年" => model yearUnit : CnLaw.Quantitative.Unit := .calendarYear
      | ADP "以后" .case => model afterReference : Tense.Connective.Relation := .after
    | PUNCT "，"
    | NOUN .nsubj
      | ADJ "封建" .amod => model feudalQualifier : ObjectId := ⟨"cn.preamble.feudalPoliticalStructure"⟩
      | PART "的" .case
      | PROPN "中国" => use_term preamble.paragraph1.sentence1.historicalChinaTerm as historicalChina
    | VERB
      | ADV "逐渐" .advmod => model gradualChange : LexicalPredicateModifier := .gradualChange
      | VERB "变成" => model transformPoliticalStructure : ObjectId := ⟨"cn.preamble.transformPoliticalStructure"⟩
      | NOUN
        | ADJ .amod
          | ADJ "半殖民地" => model semiColonial : ObjectId := ⟨"cn.preamble.semiColonialCondition"⟩
          | PUNCT "、"
          | ADJ "半封建" .conj => model semiFeudal : ObjectId := ⟨"cn.preamble.semiFeudalCondition"⟩
        | PART "的" .case
        | NOUN "国家" => use_term preamble.paragraph1.sentence1.stateTerm as stateType
    | PUNCT "。"

  | S paragraph2.sentence1 source "2[1]" retained_from .amended2004 through .amended2004
    | NOUN .obl
      | NUM "一八四０" .nummod => model historicalNumber : CnLaw.Quantitative.OrdinalIndex := ⟨1840⟩
      | NOUN "年" => model yearUnit : CnLaw.Quantitative.Unit := .calendarYear
      | ADP "以后" .case => model afterReference : Tense.Connective.Relation := .after
    | PUNCT "，"
    | NOUN .nsubj
      | ADJ "封建" .amod => model feudalQualifier : ObjectId := ⟨"cn.preamble.feudalPoliticalStructure"⟩
      | PART "的" .case
      | PROPN "中国" => use_term preamble.paragraph1.sentence1.historicalChinaTerm as historicalChina
    | VERB
      | ADV "逐渐" .advmod => model gradualChange : LexicalPredicateModifier := .gradualChange
      | VERB "变成" => model transformPoliticalStructure : ObjectId := ⟨"cn.preamble.transformPoliticalStructure"⟩
      | NOUN
        | ADJ .amod
          | ADJ "半殖民地" => model semiColonial : ObjectId := ⟨"cn.preamble.semiColonialCondition"⟩
          | PUNCT "、"
          | ADJ "半封建" .conj => model semiFeudal : ObjectId := ⟨"cn.preamble.semiFeudalCondition"⟩
        | PART "的" .case
        | NOUN "国家" => use_term preamble.paragraph1.sentence1.stateTerm as stateType
    | PUNCT "。"

  | S paragraph2.sentence1 source "2[1]" retained_from .amended2018
    | NOUN .obl
      | NUM "一八四○" .nummod => model historicalNumber : CnLaw.Quantitative.OrdinalIndex := ⟨1840⟩
      | NOUN "年" => model yearUnit : CnLaw.Quantitative.Unit := .calendarYear
      | ADP "以后" .case => model afterReference : Tense.Connective.Relation := .after
    | PUNCT "，"
    | NOUN .nsubj
      | ADJ "封建" .amod => model feudalQualifier : ObjectId := ⟨"cn.preamble.feudalPoliticalStructure"⟩
      | PART "的" .case
      | PROPN "中国" => use_term preamble.paragraph1.sentence1.historicalChinaTerm as historicalChina
    | VERB
      | ADV "逐渐" .advmod => model gradualChange : LexicalPredicateModifier := .gradualChange
      | VERB "变成" => model transformPoliticalStructure : ObjectId := ⟨"cn.preamble.transformPoliticalStructure"⟩
      | NOUN
        | ADJ .amod
          | ADJ "半殖民地" => model semiColonial : ObjectId := ⟨"cn.preamble.semiColonialCondition"⟩
          | PUNCT "、"
          | ADJ "半封建" .conj => model semiFeudal : ObjectId := ⟨"cn.preamble.semiFeudalCondition"⟩
        | PART "的" .case
        | NOUN "国家" => use_term preamble.paragraph1.sentence1.stateTerm as stateType
    | PUNCT "。"

  | S paragraph2.sentence2 source "2[2]"
    | NOUN "中国人民" .nsubj export_term chinesePeopleTerm => model chinesePeople : ObjectId := ⟨"cn.preamble.chinesePeople"⟩
    | NOUN "为国家独立、民族解放和民主自由" .obl => model struggleGoals : ObjectId := ⟨"cn.preamble.independenceLiberationFreedomGoals"⟩
    | VERB
      | VERB
        | VERB "进行" => model conductStruggle : ObjectId := ⟨"cn.preamble.conductHistoricLiberationStruggle"⟩
        | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
        | NOUN "前仆后继的英勇奋斗" .obj => model historicStruggle : ObjectId := ⟨"cn.preamble.historicLiberationStruggle"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph02

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«002-ModernTransformation»

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph02.preamble (.ordinary 0) 2
CNLAW-END-TESTS -/

import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph03
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph3.sentence1 source "3[1]"
    | NOUN .obl
      | NUM "二十" .nummod => model historicalNumber : CnLaw.Quantitative.OrdinalIndex := ⟨20⟩
      | NOUN "世纪" => model centuryUnit : CnLaw.Quantitative.Unit := .calendarCentury
    | PUNCT "，"
    | PROPN "中国" .nsubj => use_term preamble.paragraph1.sentence1.historicalChinaTerm as historicalChina
    | VERB
      | VERB "发生" => model undergoChange : ObjectId := ⟨"cn.preamble.undergoTwentiethCenturyChange"⟩
      | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
      | NOUN .obj
        | ADJ "翻天覆地" .amod => model transformativeCharacter : LexicalModifier := .transformativeCharacter
        | PART "的" .case
        | ADJ "伟大" .amod => model evaluativeGreatness : LexicalModifier := .evaluativeGreatness
        | NOUN "历史变革" => model historicalChange : ObjectId := ⟨"cn.preamble.twentiethCenturyHistoricalChange"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph03

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«003-TwentiethCentury»

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph03.preamble (.ordinary 0) 3
CNLAW-END-TESTS -/

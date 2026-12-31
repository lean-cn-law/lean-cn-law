import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph04
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph4.sentence1 source "4[1]"
    | NOUN .nsubj
      | NOUN "一九一一年" .nmod => model yearNumber : Nat := 1911
      | VERB .adjunction .acl
        | PROPN "孙中山先生" .nsubj => model sunYatSen : ObjectId := ⟨"cn.preamble.sunYatSen"⟩
        | VERB "领导" => model leadRevolution : ObjectId := ⟨"cn.preamble.leadXinhaiRevolution"⟩
        | PART "的" .case
      | NOUN "辛亥革命" => model xinhaiRevolution : ObjectId := ⟨"cn.preamble.xinhaiRevolution"⟩
    | PUNCT "，"
    | VERB
      | VERB
        | VERB "废除" => model abolishEmperorSystem : ObjectId := ⟨"cn.preamble.abolishFeudalImperialSystem"⟩
        | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
        | NOUN "封建帝制" .obj => model imperialSystem : ObjectId := ⟨"cn.preamble.feudalImperialSystem"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "创立" => model establishRepublic : ObjectId := ⟨"cn.preamble.establishRepublicOfChina"⟩
        | PART "了" .aux => model perfective2 : Aspect.ViewpointType := .perfective
        | NOUN "中华民国" .obj => model republic : ObjectId := ⟨"cn.preamble.republicOfChina"⟩
    | PUNCT "。"

  | S paragraph4.sentence2 source "4[2]"
    | CCONJ "但是"
    | PUNCT "，"
    | NOUN .nsubj
      | S .adjunction .acl
        | NOUN "中国人民" .nsubj => model chinesePeople : ObjectId := ⟨"cn.preamble.chinesePeople"⟩
        | VERB "反对" => model opposeOldRule : ObjectId := ⟨"cn.preamble.opposeImperialismFeudalism"⟩
        | NOUN .obj
          | NOUN "帝国主义" => model imperialism : ObjectId := ⟨"cn.preamble.imperialism"⟩
          | CCONJ "和"
          | NOUN "封建主义" .conj => model feudalism : ObjectId := ⟨"cn.preamble.feudalism"⟩
        | PART "的" .case
      | NOUN "历史任务" => model historicTask : ObjectId := ⟨"cn.preamble.antiImperialistFeudalHistoricTask"⟩
    | VERB
      | ADV "还" .advmod => model continuingRelevance : LexicalModifier := .continuingRelevance
      | ADV "没有" .advmod => model incompleteNegation : SourceOperation := .negation
      | VERB "完成" => model completeTask : ObjectId := ⟨"cn.preamble.completeHistoricTask"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph04

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«004-XinhaiRevolution»

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph04.preamble (.ordinary 0) 4
CNLAW-END-TESTS -/

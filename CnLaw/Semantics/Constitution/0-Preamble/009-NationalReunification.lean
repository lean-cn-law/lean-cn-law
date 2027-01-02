import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph09
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph9.sentence1 source "9[1]"
    | PROPN "台湾" .nsubj => model taiwan : ObjectId := ⟨"cn.preamble.taiwanTerritorialReferent"⟩
    | AUX "是" .cop
    | NOUN
      | NOUN .adjunction .nmod
        | NOUN
          | PROPN "中华人民共和国" .nmod => use_term preamble.paragraph5.sentence1.prcTerm as country
          | PART "的" .case
          | ADJ "神圣" .amod => model sacredCharacter : LexicalModifier := .sacredCharacter
          | NOUN "领土" => model territory : ObjectId := ⟨"cn.preamble.prcTerritory"⟩
        | PART "的" .case
      | DET "一" .det => model portionSelection : SourceOperation := .partitivePortion
      | NOUN "部分" => model part : ObjectId := ⟨"cn.preamble.territorialPart"⟩
    | PUNCT "。"

  | S unityDuty source "9[2]"
    | S .csubj
      | VERB "完成" => model completeReunification : ObjectId := ⟨"cn.preamble.completeNationalReunification"⟩
      | NOUN "统一祖国的大业" .obj => model reunification : ObjectId := ⟨"cn.preamble.nationalReunification"⟩
    | AUX "是" .cop
    | NOUN
      | NOUN .adjunction .nmod
        | VERB .adjunction .acl
          | VERB "包括" => model includeCompatriots : ObjectId := ⟨"cn.preamble.includeTaiwanCompatriots"⟩
          | NOUN "台湾同胞" .obj => model taiwanCompatriots : ObjectId := ⟨"cn.preamble.taiwanCompatriots"⟩
          | ADP "在内" .case
          | PART "的" .mark
        | NOUN "全中国人民" => model allChinesePeople : ObjectId := ⟨"cn.preamble.allChinesePeople"⟩
        | PART "的" .case
      | ADJ "神圣" .amod => model sacredCharacter : LexicalModifier := .sacredCharacter
      | NOUN "职责" => model duty : CnLaw.NKind := .duty
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph09

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«009-NationalReunification»

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph09.preamble (.ordinary 0) 9
CNLAW-END-TESTS -/

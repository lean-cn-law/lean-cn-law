import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph01
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph1.sentence1 source "1[1]"
    | PROPN "中国" .nsubj export_term historicalChinaTerm => model historicalChina : ObjectId := ⟨"cn.geography.chinaHistoricalPolity"⟩
    | AUX "是" .cop
    | NOUN
      | S .adjunction .acl
        | NOUN "世界上" .obl => model comparisonDomain : SourceOperation := .comparisonDomain
        | NOUN "历史" .nsubj => model comparisonScale : SourceOperation := .comparisonScale
        | ADV "最" .advmod => model extremalDegree : SourceOperation := .upperExtremum
        | ADJ "悠久" => model durationQuality : LexicalModifier := .extendedDuration
        | PART "的" .case
      | NOUN "国家" export_term stateTerm => model stateType : ObjectRef := (.organizationType ⟨"state"⟩)
      | PART "之一" .case => model cohortMembership : SourceOperation := .cohortMember
    | PUNCT "。"

  | S paragraph1.sentence2 source "1[2]"
    | NOUN "中国各族人民" .nsubj export_term chineseEthnicPeoplesTerm => model ethnicPeoples : ObjectId := ⟨"cn.preamble.chineseEthnicPeoples"⟩
    | VERB
      | VERB
        | ADV "共同" .advmod, { adjunctDistribution := .collective }
        | VERB "创造" => model createCulture : ObjectId := ⟨"cn.preamble.createChineseCulture"⟩
        | PART "了" .aux => model perfective1 : Aspect.ViewpointType := .perfective
        | NOUN "光辉灿烂的文化" .obj => model culture : ObjectId := ⟨"cn.preamble.chineseCulture"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "具有" => model possessTradition : ObjectId := ⟨"cn.preamble.possessRevolutionaryTradition"⟩
        | NOUN "光荣的革命传统" .obj => model tradition : ObjectId := ⟨"cn.preamble.revolutionaryTradition"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph01

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph01.preamble (.ordinary 0) 1
CNLAW-END-TESTS -/

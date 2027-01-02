import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph11
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph11.sentence1 source "11[1]"
    | PROPN "中华人民共和国" .nsubj => use_term preamble.paragraph5.sentence1.prcTerm as country
    | AUX "是" .cop
    | NOUN
      | VERB .adjunction .acl
        | NOUN "全国各族人民" .nsubj => model allEthnicPeoples : ObjectId := ⟨"cn.preamble.allEthnicPeoples"⟩
        | ADV "共同" .advmod, { adjunctDistribution := .collective }
        | VERB "缔造" => model createPRC : ObjectId := ⟨"cn.preamble.createPRC"⟩
        | PART "的" .case
      | ADJ .amod
        | ADJ "统一" => model unifiedStateQualifier : ObjectId := ⟨"cn.preamble.unifiedStateQualifier"⟩
        | PART "的" .case
      | ADJ "多民族" .amod => model multiethnicStateQualifier : ObjectId := ⟨"cn.preamble.multiethnicStateQualifier"⟩
      | NOUN "国家" => use_term preamble.paragraph1.sentence1.stateTerm as stateType
    | PUNCT "。"

  | S paragraph11.sentence2 source "11[2]" retained_from .enacted1982 through .amended2004
    | NOUN .nsubj
      | ADJ .amod
        | ADJ "平等" export_term equalStandingTerm => model equality : ObjectId := ⟨"cn.relation.ethnicEquality"⟩
        | PUNCT "、"
        | ADJ "团结" .conj export_term ethnicUnityTerm => model unity : ObjectId := ⟨"cn.relation.ethnicUnity"⟩
        | PUNCT "、"
        | ADJ "互助" .conj export_term mutualAssistanceTerm => model assistance : ObjectId := ⟨"cn.relation.ethnicMutualAssistance"⟩
      | PART "的" .case
      | NOUN "社会主义民族关系" => model ethnicRelations : ObjectId := ⟨"cn.preamble.socialistEthnicRelations"⟩
    | VERB
      | VERB
        | ADV "已经" .advmod => model perfect1 : Aspect.ViewpointType := .perfect
        | VERB "确立" => model establishEthnicRelations : ObjectId := ⟨"cn.preamble.establishSocialistEthnicRelations"⟩
      | PUNCT "，"
      | CCONJ "并"
      | VERB .conj
        | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
        | ADV "继续" .advmod => model continuation1 : Aspect.Phasal := .continuation
        | VERB "加强" => model strengthenEthnicRelations : ObjectId := ⟨"cn.preamble.strengthenSocialistEthnicRelations"⟩
    | PUNCT "。"

  | S paragraph11.sentence2 source "11[2]" retained_from .amended2018
    | NOUN .nsubj
      | ADJ .amod
        | ADJ "平等" export_term equalStandingTerm => model equality : ObjectId := ⟨"cn.relation.ethnicEquality"⟩
        | ADJ "团结" .conj export_term ethnicUnityTerm => model unity : ObjectId := ⟨"cn.relation.ethnicUnity"⟩
        | ADJ "互助" .conj export_term mutualAssistanceTerm => model assistance : ObjectId := ⟨"cn.relation.ethnicMutualAssistance"⟩
        | ADJ "和谐" .conj export_term harmonyTerm => model harmony : ObjectId := ⟨"cn.relation.ethnicHarmony"⟩
      | PART "的" .case
      | NOUN "社会主义民族关系" => model ethnicRelations : ObjectId := ⟨"cn.preamble.socialistEthnicRelations"⟩
    | VERB
      | VERB
        | ADV "已经" .advmod => model perfect1 : Aspect.ViewpointType := .perfect
        | VERB "确立" => model establishEthnicRelations : ObjectId := ⟨"cn.preamble.establishSocialistEthnicRelations"⟩
      | PUNCT "，"
      | CCONJ "并"
      | VERB .conj
        | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
        | ADV "继续" .advmod => model continuation1 : Aspect.Phasal := .continuation
        | VERB "加强" => model strengthenEthnicRelations : ObjectId := ⟨"cn.preamble.strengthenSocialistEthnicRelations"⟩
    | PUNCT "。"

  | S paragraph11.sentence3 source "11[3]"
    | ADP .adjunction .obl
      | ADP "在"
      | NOUN .obl
        | VERB .adjunction .acl
          | VERB "维护" => model maintainEthnicUnity : ObjectId := ⟨"cn.preamble.maintainEthnicUnity"⟩
          | NOUN "民族团结" .obj => model ethnicUnity : ObjectId := ⟨"cn.preamble.ethnicUnity"⟩
          | PART "的" .case
        | NOUN "斗争" => model unityStruggle : ObjectId := ⟨"cn.preamble.ethnicUnityStruggle"⟩
      | ADP "中" .case
    | PUNCT "，"
    | VERB
      | VERB
        | AUX "要" .aux =>
            model majorModalForce : ModalForce := .necessity =>
              model majorModalFlavor : ModalFlavor := .deontic
        | VERB "反对" => model opposeMajorEthnicChauvinism : ObjectId := ⟨"cn.preamble.opposeMajorEthnicChauvinism"⟩
        | NOUN "大民族主义" .obj => model majorEthnicChauvinism : ObjectId := ⟨"cn.preamble.majorEthnicChauvinism"⟩
      | PUNCT "，"
      | S
        | ADV "主要" .advmod => model principalFocus : LexicalPredicateModifier := .principalFocus
        | AUX "是" .cop
        | NOUN "大汉族主义" => model hanChauvinism : ObjectId := ⟨"cn.preamble.hanChauvinism"⟩
      | PUNCT "，"
      | VERB .conj
        | ADV "也" .advmod => model additiveFocus : LexicalModifier := .additiveFocus
        | AUX "要" .aux =>
            model localModalForce : ModalForce := .necessity =>
              model localModalFlavor : ModalFlavor := .deontic
        | VERB "反对" => model opposeLocalEthnicChauvinism : ObjectId := ⟨"cn.preamble.opposeLocalEthnicChauvinism"⟩
        | NOUN "地方民族主义" .obj => model localEthnicChauvinism : ObjectId := ⟨"cn.preamble.localEthnicChauvinism"⟩
    | PUNCT "。"

  | S paragraph11.sentence4 source "11[4]"
    | NOUN "国家" .nsubj => use_term preamble.paragraph5.sentence1.prcTerm as state
    | VERB
      | VERB
        | VERB "尽" => model makeEfforts : ObjectId := ⟨"cn.preamble.makeEffortsForEthnicProsperity"⟩
        | NOUN "一切努力" .obj => model efforts : ObjectId := ⟨"cn.preamble.effortsForEthnicProsperity"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "促进" => model promoteEthnicCommonProsperity : ObjectId := ⟨"cn.preamble.promoteEthnicCommonProsperity"⟩
        | NOUN "全国各民族的共同繁荣" .obj => model commonProsperity : ObjectId := ⟨"cn.preamble.ethnicCommonProsperity"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph11

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«011-EthnicRelations»

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph11.preamble (.ordinary 0) 11
CNLAW-END-TESTS -/

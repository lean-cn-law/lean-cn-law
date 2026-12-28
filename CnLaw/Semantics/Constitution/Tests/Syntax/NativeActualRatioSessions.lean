-- @audit-tag nativeactualratiosessions
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«064-CongressVoting»

namespace ActualRatioSources
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel
open CnLaw.VotingThreshold
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.CongressTerm (termLength)
open CnLaw.Semantics.Constitution.CongressSessions (annual)

formalized_article actual61 retained_from .enacted1982 where
  | S extraordinary source 61 "1"
    -- AI 层级原文：句子｜如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议，可以临时召集全国人民代表大会会议。
    | VERB
      | S .conditional
        -- AI 层级原文：动词短语·修饰｜如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议
        | ADV "如果", { explanation := "引出两个可独立满足的条件。" }
        | S  -- AI 层级原文：从句｜全国人民代表大会常务委员会认为必要
          | PROPN "全国人民代表大会常务委员会" .nsubj => use_term standing.npcscTerm as committee =>
              { explanation := "常委会承担召集或必要性认定。" }
          | VERB  -- AI 层级原文：动词短语｜认为必要
            | VERB "认为" => model necessity : ObjectId := ⟨"cn.constitution.art61.necessity"⟩ => { explanation := "常委会的认定。" }
            | ADJ "必要" .xcomp, { explanation := "须认定本次临时会议必要。" }
        | PUNCT "，"
        | CCONJ "或者" .any, { explanation := "两条路径择一即可。" }
        | S .conj  -- AI 层级原文：从句｜有五分之一以上的全国人民代表大会代表提议
          | VERB "有" .compound, { explanation := "须有实际提议。" }
          | NOUN .nsubj  -- AI 层级原文：名词短语｜五分之一以上的全国人民代表大会代表
            | NOUN .nummod  -- AI 层级原文：名词短语·修饰｜五分之一以上的
              | NOUN  -- AI 层级原文：名词短语｜五分之一以上
                | NOUN .nmod
                  | NUM "五" => model ratioDenominator : Nat := 5 => { explanation := "法定分母的实际数词。" }
                  | PART "分之" .case => model ratioRole : RatioTokenRole := .division => { explanation := "真实分数关系。" }
                | NUM "一" => model ratio : Nat := 1 => { explanation := "以全体全国人大代表为比例基数。" }
                | ADV "以上" .advmod => model inclusive : ThresholdKind := .ge => { explanation := "包含恰好五分之一。" }
              | PART "的", { explanation := "比例限定提议代表。" }
            | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
              | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as congress =>
                  { explanation := "本条所称全国人民代表大会。" }
              | NOUN "代表" => use_term composition.deputyTerm as deputy => { explanation := "全国人大代表。" }
          | VERB "提议" =>
              model proposal : ObjectId := ⟨"cn.constitution.art61.proposal"⟩ =>
                { explanation := "对象是本次临时会议。" }
      | PUNCT "，"
      | VERB as conveningFrame  -- AI 层级原文：动词短语｜可以临时召集全国人民代表大会会议
        | AUX "可以" => model permissionMode : NKind := .permission => { explanation := "许可召集。" }
        | ADV "临时" .advmod =>
            model special : ObjectId := ⟨"cn.constitution.art61.special"⟩ =>
              { explanation := "限定召集类型。" }
        | VERB "召集" => use_term annual.conveneTerm as convene => { explanation := "与通常召集行为同类。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜全国人民代表大会会议
          | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as body => { explanation := "被召集会议所属机关。" }
          | NOUN "会议" =>
              use_term annual.meetingTerm as meeting =>
                { explanation := "全国人大会议，个案按会议标识查证。" }
    | PUNCT "。"

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]

#guard (actual61.reviewProjection.get.sentences.map (·.source.quotation)).eraseDups ==
  ((CongressSessions.article61.reviewProjection.get.sentences.filter
    (fun row => row.source.quotation.startsWith "如果全国人民代表大会常务委员会")).map (·.source.quotation)).eraseDups

 #guard editions.all fun e =>
  (extraordinary.conveningFrame.queryAt e).any fun source =>
    (source.tree.fieldOccurrence? ``extraordinary.proposal).any fun occurrence =>
      (source.tree.predicateFrameAt? ⟨occurrence.1.toList.dropLast⟩).any fun frame =>
        (frame.ratioCriterionFor? .nsubj none).any fun report =>
          report.domain.value == some extraordinary.deputy &&
          report.operand.threshold == { num := 1, den := 5, kind := .ge } &&
          report.operand.numerator.isSome && report.operand.denominator.isSome && report.operand.relation.isSome &&
          report.operand.threshold.status (some (1,5)) == .established &&
          report.operand.threshold.status (some (1,6)) == .negated &&
          report.operand.threshold.status (some (6,5)) == .undetermined &&
          report.base.isNone && frame.predicate == some extraordinary.proposal


end ActualRatioSources

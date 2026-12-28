-- @audit-tag nativeactualratioterm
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

formalized_article actual60 retained_from .enacted1982 where
  | S exceptional source 60 "2"
    -- AI 层级原文：句子｜如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。
    | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜如果遇到不能进行选举的非常情况
      | ADV "如果", { explanation := "以下条件约束推迟选举和延长任期。", value := .term exceptional.emergency }
      | VERB "遇到", { explanation := "须有非常情况发生。", value := .term exceptional.emergency }
      | NOUN  -- AI 层级原文：名词短语｜不能进行选举的非常情况
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜不能进行选举的
          | VERB  -- AI 层级原文：动词短语｜不能进行选举
            | AUX "不能" =>
                model prevent : ObjectId := ⟨"cn.constitution.art60.prevent"⟩ =>
                  { explanation := "须达到不能进行选举的程度，非仅有困难。" }
            | VERB "进行", { explanation := "不能进行的事项是选举。", value := .term exceptional.prevent }
            | NOUN "选举" =>
                use_term presiding.electionTerm as election =>
                  { explanation := "不能选举的事实须关联本次换届。" }
          | PART "的", { explanation := "限定非常情况。", value := .term exceptional.prevent }
        | NOUN "非常情况" export_term emergencyTerm =>
            model emergency : ObjectId := ⟨"cn.constitution.art60.emergency"⟩ =>
              { explanation := "须核实具体情形与不能进行本次选举的关系。" }
    | PUNCT "，"
    | VERB .adjunction as voteFrame
      -- AI 层级原文：动词短语·修饰｜由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由全国人民代表大会常务委员会
        | ADP "由", { explanation := "由常委会表决。", value := .term exceptional.committee }
        | PROPN "全国人民代表大会常务委员会" .obl => use_term standing.npcscTerm as committee =>
            { explanation := "不将常委会替换为大会或其他机关。" }
      | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜以全体组成人员的三分之二以上的多数
        | ADP "以", { explanation := "引入表决要求。", value := .term exceptional.approve }
        | NOUN .obl  -- AI 层级原文：名词短语｜全体组成人员的三分之二以上的多数
          | NOUN .nmod  -- AI 层级原文：名词短语·修饰｜全体组成人员的
            | NOUN  -- AI 层级原文：名词短语｜全体组成人员
              | DET "全体" .det =>
                  model base : DenominatorBase := .totalEligible =>
                    { explanation := "以全体为分母，不以出席者为分母。" }
              | NOUN "组成人员" =>
                  model members : ObjectId := ⟨"cn.constitution.art60.members"⟩ =>
                    { explanation := "这里限常委会组成人员。" }
            | PART "的", { explanation := "全体成员为计算基数。" }
          | NOUN .nummod  -- AI 层级原文：名词短语·修饰｜三分之二以上的
            | NOUN  -- AI 层级原文：名词短语｜三分之二以上
              | NOUN .nmod
                | NUM "三" => model ratioDenominator : Nat := 3 => { explanation := "法定分母的实际数词。" }
                | PART "分之" .case => model ratioRole : RatioTokenRole := .division => { explanation := "真实分数关系。" }
              | NUM "二" => model ratio : Nat := 2 => { explanation := "按整数交叉相乘核对比例。" }
              | ADV "以上" .advmod => model inclusive : ThresholdKind := .ge => { explanation := "恰好达到门槛也通过。" }
            | PART "的", { explanation := "修饰多数。" }
          | NOUN "多数" => model majority : RatioTokenRole := .proportionHead => { explanation := "实际比例短语的名词中心，不提供独立门槛。" }
      | VERB "通过" =>
          model approve : ObjectId := ⟨"cn.constitution.art60.approve"⟩ =>
            { explanation := "表决必须针对本次换届的推迟与延任。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜可以推迟选举，延长本届全国人民代表大会的任期
      | AUX "可以" => model allowance : NKind := .permission => { explanation := "通过后的许可，不说明已经执行。" }
      | VERB  -- AI 层级原文：动词短语｜推迟选举，延长本届全国人民代表大会的任期
        | VERB  -- AI 层级原文：动词短语｜推迟选举
          | VERB "推迟" =>
              model deferElection : ObjectId := ⟨"cn.constitution.art60.deferElection"⟩ =>
                { explanation := "对象为选举，不是大会会议。" }
          | NOUN "选举" => use_term presiding.electionTerm as deferred => { explanation := "前述同一次选举。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜延长本届全国人民代表大会的任期
          | VERB "延长" =>
              model extend : ObjectId := ⟨"cn.constitution.art60.extend"⟩ =>
                { explanation := "延长本届任期，不能推出下届任期变更。" }
          | NOUN  -- AI 层级原文：名词短语｜本届全国人民代表大会的任期
            | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜本届全国人民代表大会的
              | NOUN  -- AI 层级原文：名词短语｜本届全国人民代表大会
                | DET "本届" =>
                    model current : ObjectId := ⟨"cn.constitution.art60.current"⟩ =>
                      { explanation := "指向本届全国人大。" }
                | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
                    { explanation := "本条任期及换届所涉的全国人大。" }
              | PART "的", { explanation := "限定任期所属。", value := .term exceptional.current }
            | NOUN "任期" =>
                use_term termLength.tenureTerm as tenure =>
                  { explanation := "本届任期，不推断延长的具体长度。" }
    | PUNCT "。"

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]

#guard (actual60.reviewProjection.get.sentences.map (·.source.quotation)).eraseDups ==
  ((CongressTerm.article60.reviewProjection.get.sentences.filter
    (fun row => row.source.quotation.startsWith "如果遇到")).map (·.source.quotation)).eraseDups

 #guard editions.all fun e =>
  (exceptional.voteFrame.queryAt e).any fun q =>
    (q.value.ratioCriterionFor? .advmod (some .nmod)).any fun report =>
      report.domain.value == some exceptional.members &&
      report.operand.threshold == atLeastTwoThirds &&
      report.operand.numerator.isSome && report.operand.denominator.isSome && report.operand.relation.isSome &&
      report.operand.numerator.map (·.source) != report.operand.denominator.map (·.source) &&
      report.approvalStatus { total := 12, present := 12, yes := 8 } == .established &&
      report.approvalStatus { total := 12, present := 12, yes := 7 } == .negated &&
      report.approvalStatus { total := 0, present := 0, yes := 0 } == .undetermined &&
      report.approvalStatus { total := 13, excluded := 1, present := 12, yes := 8 } == .undetermined &&
      report.base.any (·.value == .totalEligible) &&
      q.value.predicate == some exceptional.approve &&
      (q.value.argumentAt? .obl).any (fun arg =>
        arg.bindings.any (fun actor => actor.reference? == some (.object ⟨"cn-npcsc"⟩)))


end ActualRatioSources

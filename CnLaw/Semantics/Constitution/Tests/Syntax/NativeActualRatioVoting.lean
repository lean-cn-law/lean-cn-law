-- @audit-tag nativeactualratiovoting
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

formalized_article actual64 retained_from .enacted1982 where
  | S amendment source 64 "1"
    -- AI 层级原文：句子｜宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议，并由全国人民代表大会以全体代表的三分之二以上的多数通过。
    | NOUN  -- AI 层级原文：名词短语｜宪法的修改
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜宪法的
        | NOUN "宪法" =>
          use_term constitutionalSupremacy.constitutionTerm as constitution =>
            { explanation := "修改的对象为宪法。" }
        | PART "的", { explanation := "将修改的对象限定为宪法。", value := .term amendment.constitution }
      | VERB "修改" =>
        model revision : ObjectId := ⟨"cn.constitution.art64.revision"⟩ =>
          { explanation := "引用第六十二条修改宪法的职权。修宪议案类别另用于核对提议和表决记录。" }
    | PUNCT "，"
    | VERB as proposalFrame  -- AI 层级原文：动词短语｜由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议
      | ADP .adjunction .obl
        -- AI 层级原文：介词短语·修饰｜由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表
        | ADP "由",
          { explanation := "引出下方并列的两条提议路径，不把常委会当作通过机关。", value := .term amendment.committee }
        | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表
          | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as committee =>
              { explanation := "实际提出修宪提议的机关。" }
          | CCONJ "或者" .any, { explanation := "两条提议路径择一即可。" }
          | NOUN .conj  -- AI 层级原文：名词短语｜五分之一以上的全国人民代表大会代表
            | NOUN .nummod  -- AI 层级原文：名词短语·修饰｜五分之一以上的
              | NOUN  -- AI 层级原文：名词短语｜五分之一以上
                | NOUN .nmod
                  | NUM "五" => model proposalRatioDenominator : Nat := 5 => { explanation := "法定分母的实际数词。" }
                  | PART "分之" .case => model proposalRatioTokenRole : RatioTokenRole := .division => { explanation := "真实分数关系。" }
                | NUM "一" => model proposalRatio : Nat := 1 => { explanation := "以全体全国人大代表为基数。" }
                | ADV "以上" .advmod =>
                  model proposalComparator : ThresholdKind := .ge =>
                    { explanation := "包含恰好五分之一。" }
              | PART "的",
                { explanation := "比例限制提议代表这一支，不限缩常委会路径。", value := .term amendment.proposalComparator }
            | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
              | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as deputyBody =>
                  { explanation := "全国人大本身；不等同常委会。" }
              | NOUN "代表" =>
                use_term composition.deputyTerm as proposingDeputy =>
                  { explanation := "全国人大代表；人数由同案证据核定。" }
      | VERB "提议" =>
        model propose : ObjectId := ⟨"cn.constitution.art64.proposeAmendment"⟩ =>
          { explanation := "核同一修宪事项的实际提议，不等于已经通过。" }
    | PUNCT "，"
    | CCONJ "并", { explanation := "通过另有机关和票数要求；提议成立不是通过。", value := .term amendment.propose }
    | VERB .conj as adoptionFrame  -- AI 层级原文：动词短语｜由全国人民代表大会以全体代表的三分之二以上的多数通过
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
        | ADP "由", { explanation := "引出通过机关。", value := .term amendment.congress }
        | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as congress =>
            { explanation := "全国人大本身；不等同常委会。" }
      | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜以全体代表的三分之二以上的多数
        | ADP "以", { explanation := "引出通过的赞成票门槛。", value := .term amendment.voteComparator }
        | NOUN .obl  -- AI 层级原文：名词短语｜全体代表的三分之二以上的多数
          | NOUN .nmod  -- AI 层级原文：名词短语·修饰｜全体代表的
            | NOUN  -- AI 层级原文：名词短语｜全体代表
              | DET "全体" .det =>
                model allDeputies : ScopeQuantifier := .universal =>
                  { explanation := "所有代表，不是到会代表或投票代表。" }
              | NOUN "代表" =>
                use_term composition.deputyTerm as voteDeputy =>
                  { explanation := "全国人大代表；人数由同案证据核定。" }
            | PART "的", { explanation := "明确表决门槛的分母。" }
          | NOUN  -- AI 层级原文：名词短语｜三分之二以上的多数
            | NOUN .nummod  -- AI 层级原文：名词短语·修饰｜三分之二以上的
              | NOUN  -- AI 层级原文：名词短语｜三分之二以上
                | NOUN .nmod
                  | NUM "三" => model voteRatioDenominator : Nat := 3 => { explanation := "法定分母的实际数词。" }
                  | PART "分之" .case => model voteRatioTokenRole : RatioTokenRole := .division => { explanation := "真实分数关系。" }
                | NUM "二" => model voteRatio : Nat := 2 => { explanation := "通过修宪的赞成比例。" }
                | ADV "以上" .advmod =>
                  model voteComparator : ThresholdKind := .ge =>
                    { explanation := "恰好三分之二也达到门槛。" }
              | PART "的", { explanation := "三分之二以上限定多数。" }
            | NOUN "多数" => model majority : RatioTokenRole := .proportionHead => { explanation := "实际比例短语的名词中心，不提供独立门槛。" }
      | VERB "通过" =>
        model adopt : ObjectId := ⟨"cn.constitution.art64.adoptMotion"⟩ =>
          { explanation := "只核验本案的表决机关与赞成门槛。" }
    | PUNCT "。"
  | S ordinaryMotion source 64 "2"  -- AI 层级原文：句子｜法律和其他议案由全国人民代表大会以全体代表的过半数通过。
    | NOUN .obj  -- AI 层级原文：名词短语｜法律和其他议案
      | NOUN "法律" =>
        use_term constitutionalSupremacy.nationalLawTerm as nationalLaw =>
          { explanation := "本款所说由全国人大表决的法律，不把行政法规并入此项。" }
      | CCONJ "和", { explanation := "两类事项各适用同一表决规则。", value := .term ordinaryMotion.adopt }
      | NOUN .conj  -- AI 层级原文：名词短语｜其他议案
        | DET "其他",
          { explanation := "指本句法律之外的其他议案，不据此推定任何事项都是议案。", value := .term ordinaryMotion.otherBill }
        | NOUN "议案" =>
          model otherBill : ObjectId := ⟨"cn.constitution.art64.otherBill"⟩ =>
            { explanation := "议案类别由外部事实核定。" }
    | VERB as adoptionFrame  -- AI 层级原文：动词短语｜由全国人民代表大会以全体代表的过半数通过
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由全国人民代表大会
        | ADP "由", { explanation := "引出通过机关。", value := .term ordinaryMotion.congress }
        | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as congress =>
            { explanation := "全国人大本身；不等同常委会。" }
      | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜以全体代表的过半数
        | ADP "以", { explanation := "引出通过的赞成票门槛。", value := .term ordinaryMotion.threshold }
        | NOUN .obl  -- AI 层级原文：名词短语｜全体代表的过半数
          | NOUN .nmod  -- AI 层级原文：名词短语·修饰｜全体代表的
            | NOUN  -- AI 层级原文：名词短语｜全体代表
              | DET "全体" .det =>
                model allDeputies : ScopeQuantifier := .universal =>
                  { explanation := "所有代表，不是到会代表或投票代表。" }
              | NOUN "代表" =>
                use_term composition.deputyTerm as voteDeputy =>
                  { explanation := "全国人大代表；人数由同案证据核定。" }
            | PART "的", { explanation := "明确表决门槛的分母。" }
          | NUM "过半数" => model threshold := strictHalf => { explanation := "严格超过全体代表的一半。" }
      | VERB "通过" =>
        model adopt := amendment.adopt =>
          { explanation := "复用第一款的通过行为；本款适用不同事项与门槛。" }
    | PUNCT "。"



end ActualRatioSources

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

private def editions : List Edition :=
  [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]

#guard (actual64.reviewProjection.get.sentences.map (·.source.quotation)).eraseDups ==
  (CongressVoting.article64.reviewProjection.get.sentences.map (·.source.quotation)).eraseDups

 #guard editions.all fun e =>
  (amendment.proposalFrame.queryAt e).any fun q =>
    (q.value.ratioForDomain? .obl none (.object amendment.proposingDeputy)).any fun report =>
      report.operand.threshold == { num := 1, den := 5, kind := .ge } &&
      report.operand.numerator.isSome && report.operand.denominator.isSome && report.operand.relation.isSome &&
      report.operand.threshold.status (some (1,5)) == .established &&
      report.operand.threshold.status (some (1,6)) == .negated &&
      report.operand.threshold.status (some (6,5)) == .undetermined &&
      report.base.isNone && q.value.predicate == some amendment.propose &&
      (q.value.ratioForDomain? .obl none (.object ⟨"cn-npcsc"⟩)).isNone

 #guard editions.all fun e =>
  (amendment.adoptionFrame.queryAt e).any fun q =>
    (q.value.ratioCriterionFor? .advmod (some .nmod)).any fun report =>
      report.operand.threshold == atLeastTwoThirds &&
      report.operand.numerator.isSome && report.operand.denominator.isSome && report.operand.relation.isSome &&
      report.operand.numerator.map (·.source) != report.operand.denominator.map (·.source) &&
      report.approvalStatus { total := 12, present := 12, yes := 8 } == .established &&
      report.approvalStatus { total := 12, present := 12, yes := 7 } == .negated &&
      report.approvalStatus { total := 0, present := 0, yes := 0 } == .undetermined &&
      report.approvalStatus { total := 13, excluded := 1, present := 12, yes := 8 } == .undetermined &&
      report.base.any (·.value == .totalEligible) &&
      report.domain.value == some amendment.voteDeputy &&
      q.value.predicate == some amendment.adopt &&
  (ordinaryMotion.adoptionFrame.queryAt e).any fun q =>
    (q.value.ratioCriterionFor? .advmod (some .nmod)).any fun report =>
      report.operand.threshold == strictHalf &&
      report.approvalStatus { total := 12, present := 12, yes := 6 } == .negated &&
      report.approvalStatus { total := 12, present := 12, yes := 7 } == .established &&
      report.base.any (·.value == .totalEligible) &&
      report.domain.value == some ordinaryMotion.voteDeputy

-- Same text, wrong comparator role: never silently accept an unbound
-- numeric threshold or apply the proposal threshold to adoption.
 #guard Id.run do
  let q := amendment.adoptionFrame.query
  let wrong : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``amendment.voteRatioTokenRole then node.withDependency .advmod else node
  return q.tree.components.map (·.text) == wrong.components.map (·.text) &&
    (match ({ q with tree := wrong, originCertificate := none }).validatedPredicateFrame with
     | .error _ => true
     | .ok frame => (frame.ratioCriterionFor? .advmod (some .nmod)).isNone)


private def proposalCount (count population : Nat) : NativeRatioCountCase where
  predicate := some amendment.propose
  role := .obl
  domain := .object amendment.proposingDeputy
  caseKey := "amendment-proposal"
  observe frame criterion :=
    if frame.predicate == some amendment.propose &&
        criterion.domain.reference? == some (.object amendment.proposingDeputy)
    then some { caseKey := "amendment-proposal", count, total := population }
    else none

private def committeeObservation (status : FactStatus) (caseKey : String := "amendment-proposal")
    (wrongSource : Bool := false)
    (frame : SourcePredicateFrame) (member : SourceNominalMember) : Option SourceCaseFactSample := do
  let binding ← member.headBinding
  guard (frame.predicate == some amendment.propose && binding.reference? == some (.object ⟨"cn-npcsc"⟩))
  return { caseKey, source := if wrongSource then frame.headSource else member.headSource, status }

#guard editions.all fun edition =>
  (amendment.proposalFrame.queryAt edition).any fun q =>
    (proposalCount 1 5).evaluateChoice q (committeeObservation .negated) == some .established &&
    (proposalCount 1 6).evaluateChoice q (committeeObservation .established) == some .established &&
    (proposalCount 1 6).evaluateChoice q (committeeObservation .negated) == some .negated &&
    (proposalCount 1 6).evaluateChoice q (committeeObservation .undetermined) == some .undetermined &&
    (proposalCount 1 6).evaluateChoice q (committeeObservation .established "wrong-case") == some .undetermined &&
    (proposalCount 1 6).evaluateChoice q (committeeObservation .established (wrongSource := true)) == some .undetermined &&
    (proposalCount 1 5).evaluateChoice q (fun _ _ => none) == some .established &&
    (proposalCount 1 0).evaluateChoice q (committeeObservation .negated) == some .undetermined

-- In an actual Chinese split fraction the lexical denominator precedes
-- the numerator. It is the typed grammatical relation, not this order,
-- which selects their meaning.
#guard (amendment.proposalFrame.queryAt .amended2018).any fun q =>
  (q.value.ratioForDomain? .obl none (.object amendment.proposingDeputy)).any fun report =>
    match report.operand.denominator,report.operand.numerator with
    | some den,some num =>
      let paths := q.tree.positionedSubtrees.map Prod.fst
      paths.idxOf den.source < paths.idxOf num.source &&
        den.source != num.source
    | _,_ => false

end ActualRatioSources

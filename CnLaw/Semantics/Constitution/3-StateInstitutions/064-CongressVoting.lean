import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Kernel.Quantitative.VotingEvidence

/-!
# 全国人大修宪提议与表决

先核修宪提议，再分别核修宪议案与普通议案的表决门槛。人数均以全体代表为基数；
个案证据须对应本案，票数门槛不推导出席门槛、程序完备或生效。
-/
namespace CnLaw.Semantics.Constitution.CongressVoting

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.VotingThreshold

formalized_article article64
  retained_from .enacted1982
  where
  | S amendment source 64 "1"
    -- AI 层级原文：句子｜宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议，并由全国人民代表大会以全体代表的三分之二以上的多数通过。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜宪法的修改
      | NOUN .nmod  -- AI 层级原文：名词短语·修饰｜宪法的
        | NOUN "宪法" =>
          use_term constitutionalSupremacy.constitutionTerm as constitution =>
            { explanation := "修改的对象为宪法。" }
        | PART "的", { explanation := "将修改的对象限定为宪法。" }
      | VERB "修改" =>
        model revision : ObjectId := ⟨"cn.constitution.art64.revision"⟩ =>
          { explanation := "引用第六十二条修改宪法的职权。修宪议案类别另用于核对提议和表决记录。" }
    | PUNCT "，"
    | VERB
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
end CnLaw.Semantics.Constitution.CongressVoting

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«064-CongressVoting»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Kernel.Syntax.Verification.Effect

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CongressVoting
open CnLawNational.N.Constitution.S001
open CnLaw.VotingThreshold

private def sentences64 := article64.reviewProjection.get.sentences
#guard sentences64.length == 12
#guard (sentences64.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences64.map (·.source.quotation)).eraseDups == (i_136.rules ++ i_137.rules).map (·.quote)
#guard sentences64.all fun row =>
  let q := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  if row.source.provision.paragraph == "1" then
    q.contains ["全国人民代表大会常务委员会","或者","五分之一以上的全国人民代表大会代表"] &&
    q.contains ["三分之","二","以上"] && q.contains ["全体","代表"] &&
    q.contains ["由全国人民代表大会","以全体代表的三分之二以上的多数","通过"] &&
    q.any fun level => level.contains "并" && level.contains "由全国人民代表大会以全体代表的三分之二以上的多数通过"
  else
    q.contains ["法律","和","其他议案"] && q.contains ["全体","代表"] &&
    q.contains ["由全国人民代表大会","以全体代表的过半数","通过"]

private def motion64 : ObjectId := ⟨"matter-a"⟩
private def another64 : ObjectId := ⟨"matter-b"⟩
private def legislature64 : CnLaw.Objects.ObjectRef := .object ⟨"cn-npc"⟩
private def standing64 : CnLaw.Objects.ObjectRef := .object ⟨"cn-npcsc"⟩
private def committeeProof64 (key : ObjectId) (known : FactStatus)
    (matter : ObjectId) (actor : CnLaw.Objects.ObjectRef) (action target constitution : ObjectId) :=
  if matter == key && actor == standing64 && action == ⟨"cn.constitution.art64.proposeAmendment"⟩ &&
    target == ⟨"cn.constitution.art64.revision"⟩ && constitution == ⟨"cn.constitution.art5.constitution"⟩
  then known else .undetermined
private def signatures64 (key : ObjectId) (record : Option (Nat × Nat))
    (matter : ObjectId) (body : CnLaw.Objects.ObjectRef) (role action target constitution : ObjectId) :=
  if matter == key && body == legislature64 && role == ⟨"cn.constitution.art59.deputy"⟩ &&
    action == ⟨"cn.constitution.art64.proposeAmendment"⟩ &&
    target == ⟨"cn.constitution.art64.revision"⟩ && constitution == ⟨"cn.constitution.art5.constitution"⟩
  then record else none
private def tallies64 (key category : ObjectId) (record : Option (Nat × Nat))
    (matter : ObjectId) (body : CnLaw.Objects.ObjectRef) (action actualCategory role : ObjectId) (denominator : ScopeQuantifier) :=
  if matter == key && body == legislature64 && action == ⟨"cn.constitution.art64.adoptMotion"⟩ &&
      actualCategory == category && role == ⟨"cn.constitution.art59.deputy"⟩ && decide (denominator = .universal)
  then record else none

-- Current selected actual frames; the independent evidence oracles above
-- continue checking actual authority, case, action, target and population.
private def actualFrame64? (edition : Edition) (paragraph : String) (key : Lean.Name) :
    Option SourcePredicateFrame := do
  let [source] := (article64.nativeSourcesAt edition).filter
    (fun source => source.reading.source.provision.paragraph == paragraph) | none
  source.nativeFrameFor? key

private def proposalFrame64 : SourcePredicateFrame :=
  (actualFrame64? .amended2018 "1" ``amendment.propose).get (by decide +kernel)

private def adoptionFrame64 : SourcePredicateFrame :=
  (actualFrame64? .amended2018 "1" ``amendment.adopt).get (by decide +kernel)

private def ordinaryFrame64 : SourcePredicateFrame :=
  (actualFrame64? .amended2018 "2" ``ordinaryMotion.adopt).get (by decide +kernel)

-- A single whole-sentence source selection supplies the actual passive
-- subject to both predicates; neither one names a second author target.
#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  (actualFrame64? edition "1" ``amendment.propose).any fun proposal =>
    (actualFrame64? edition "1" ``amendment.adopt).any fun adoption =>
      proposal.membersAt? .nsubj == some [amendment.revision] &&
      adoption.membersAt? .nsubj == some [amendment.revision] &&
      (proposal.argumentAt? .nsubj).map (·.source) == (adoption.argumentAt? .nsubj).map (·.source) &&
      (proposal.ratioForDomain? .obl none (.object amendment.proposingDeputy)).any
        (fun criterion => criterion.operand.threshold == {num := 1, den := 5, kind := .ge}) &&
      (adoption.ratioCriterionFor? .advmod (some .nmod)).any
        (fun criterion => criterion.operand.threshold == atLeastTwoThirds) &&
      (actualFrame64? edition "2" ``ordinaryMotion.adopt).any fun ordinary =>
        (ordinary.ratioCriterionFor? .advmod (some .nmod)).any
          (fun criterion => criterion.operand.threshold == strictHalf)

private def revisionTarget64? (frame : SourcePredicateFrame) : Option (ObjectId × ObjectId) := do
  let argument ← frame.argumentAt? .nsubj
  let [geometry] := argument.nominalStructure | none
  let head ← geometry.headBinding.bind (·.value)
  let owner ← (geometry.ownerAlong? [.nmod]).bind (·.value)
  return (head,owner)

private def proposalThreshold64 : RatioThreshold :=
  ((proposalFrame64.ratioForDomain? .obl none (.object amendment.proposingDeputy)).get
    (by decide +kernel)).operand.threshold

private def approvalThreshold64 : RatioThreshold :=
  ((adoptionFrame64.ratioCriterionFor? .advmod (some .nmod)).get
    (by decide +kernel)).operand.threshold

private def ordinaryThreshold64 : RatioThreshold :=
  ((ordinaryFrame64.ratioCriterionFor? .advmod (some .nmod)).get
    (by decide +kernel)).operand.threshold

private def proposalAt64 (matter : ObjectId)
    (committee : ObjectId → ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus)
    (deputies : ObjectId → ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → Option (Nat × Nat))
    (frame : SourcePredicateFrame := proposalFrame64) : FactStatus :=
  match revisionTarget64? frame with
  | none => .undetermined
  | some (target,constitution) =>
    let facts : NativeRatioCountCase := {
      predicate := some amendment.propose
      role := .obl
      domain := .object amendment.proposingDeputy
      caseKey := matter.key
      observe := fun selected criterion => do
        let action ← selected.predicate
        let member ← criterion.domain.value
        let arg ← selected.argumentAt? .obl
        let [geometry] := arg.nominalStructure.filter (fun candidate =>
          candidate.headBinding == some criterion.domain) | none
        let body ← geometry.ownerAlong? [.nmod]
        let body ← body.reference?
        let (count,total) ← deputies matter body member action target constitution
        return { caseKey := matter.key, count := count, total := total } }
    (facts.assessChoice frame (fun selected member => do
      let actor ← member.headBinding.bind SourceBinding.reference?
      let act ← selected.predicate
      return {
        caseKey := matter.key
        source := member.headSource
        status := committee matter actor act target constitution })).getD .undetermined

private def voteCounts64 (frame : SourcePredicateFrame) (matter : ObjectId)
    (actor : ObjectRef) (category : ObjectId) (population : ObjectId)
    (tally : ObjectId → ObjectRef → ObjectId → ObjectId → ObjectId → ScopeQuantifier → Option (Nat × Nat)) :
    FactStatus :=
  match frame.singleBindingAt? .obl with
  | none => .undetermined
  | some actual =>
    if actual.reference? != some actor then .negated else
      let facts : NativeRatioCountCase := {
        predicate := some amendment.adopt
        role := .advmod
        domainRole := some .nmod
        domain := .object population
        base := some .totalEligible
        caseKey := matter.key
        observe := fun selected criterion => do
          let action ← selected.predicate
          let role ← criterion.domain.value
          let (count,total) ← tally matter actor action category role .universal
          return { caseKey := matter.key, count := count, total := total } }
      (facts.assess frame).getD .undetermined

private def voteAt64 (matter : ObjectId) (actor : ObjectRef)
    (tally : ObjectId → ObjectRef → ObjectId → ObjectId → ObjectId → ScopeQuantifier → Option (Nat × Nat))
    (frame : SourcePredicateFrame := adoptionFrame64) : FactStatus :=
  match revisionTarget64? frame with
  | none => .undetermined
  | some (target,_) => voteCounts64 frame matter actor target amendment.voteDeputy tally

private def ordinaryVoteAt64 (matter : ObjectId) (actor : ObjectRef) (category : ObjectId)
    (tally : ObjectId → ObjectRef → ObjectId → ObjectId → ObjectId → ScopeQuantifier → Option (Nat × Nat)) :
    FactStatus :=
  if (ordinaryFrame64.membersAt? .obj).any (·.contains category) then
    voteCounts64 ordinaryFrame64 matter actor category ordinaryMotion.voteDeputy tally
  else .undetermined

-- An explicitly chosen hypothetical interpretation changes only the
-- actual comparator occurrence in the derived semantic frame. Source
-- role, population, actor and other clauses remain exactly as selected.
private def strictBoundary64 (frame : SourcePredicateFrame) (key : Lean.Name) : SourcePredicateFrame :=
  { frame with arguments := frame.arguments.map fun argument =>
    { argument with nominalStructure := argument.nominalStructure.map fun member =>
      { member with attachments := member.attachments.map fun edge =>
        match edge.facet with
        | some (.bound binding) =>
          if binding.declaration == key && binding.meaning == some (.ratioBoundary .ge) then
            { edge with facet := some (.bound { binding with meaning := some (.ratioBoundary .gt) }) }
          else edge
        | _ => edge } } }

#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  (actualFrame64? edition "1" ``amendment.propose).any fun proposal =>
    (actualFrame64? edition "1" ``amendment.adopt).any fun adoption =>
      proposalAt64 motion64 (committeeProof64 motion64 .negated)
        (signatures64 motion64 (some (2,10))) proposal == .established &&
      proposalAt64 motion64 (committeeProof64 motion64 .negated)
        (signatures64 motion64 (some (1,10))) proposal == .negated &&
      proposalAt64 motion64 (committeeProof64 another64 .established)
        (signatures64 motion64 (some (1,10))) proposal == .undetermined &&
      voteAt64 motion64 legislature64
        (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ (some (8,12))) adoption == .established &&
      voteAt64 motion64 legislature64
        (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ (some (7,12))) adoption == .negated &&
      voteAt64 motion64 standing64
        (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ (some (12,12))) adoption == .negated
#guard [none, some (0, 0), some (11, 10)].all fun record =>
  proposalAt64 motion64 (committeeProof64 motion64 .negated) (signatures64 motion64 record) ==
    .undetermined &&
  proposalAt64 motion64 (committeeProof64 motion64 .established) (signatures64 motion64 record) ==
    .established

#guard proposalAt64 motion64 (committeeProof64 motion64 .established) (signatures64 motion64 none) ==
  .established
#guard proposalAt64 motion64 (committeeProof64 motion64 .negated) (signatures64 motion64 (some (2,10))) ==
  .established
#guard proposalAt64 motion64 (committeeProof64 motion64 .negated) (signatures64 motion64 (some (1,10))) ==
  .negated
#guard proposalAt64 motion64 (committeeProof64 another64 .established) (signatures64 motion64 (some (1,10))) ==
  .undetermined
#guard proposalAt64 motion64 (committeeProof64 motion64 .negated) (signatures64 another64 (some (2,10))) ==
  .undetermined
#guard [(some (7,12),FactStatus.negated),(some (8,12),.established),(some (12,12),.established),
    (none,.undetermined),(some (0,0),.undetermined),(some (13,12),.undetermined)].all fun (record, expected) =>
  voteAt64 motion64 legislature64 (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ record) ==
    expected
#guard voteAt64 motion64 standing64 (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ (some (12,12))) ==
  .negated
#guard voteAt64 motion64 legislature64 (tallies64 another64 ⟨"cn.constitution.art64.revision"⟩ (some (8,12))) ==
  .undetermined
#guard [ObjectId.mk "cn.constitution.art5.nationalLaw",⟨"cn.constitution.art64.otherBill"⟩].all fun category =>
  [(some (6,12),FactStatus.negated),(some (7,12),.established),(none,.undetermined),
    (some (13,12),.undetermined)].all fun (record, expected) =>
  ordinaryVoteAt64 motion64 legislature64 category (tallies64 motion64 category record) == expected
#guard ordinaryVoteAt64 motion64 legislature64 ⟨"cn.constitution.art64.revision"⟩
  (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ (some (7,12))) == .undetermined

-- 这里只证明人数比较。分母的法律身份、同案证据、零基数与超额票数另由上面的查询核验。
private theorem proposalThreshold64_eq :
    proposalThreshold64 = (⟨1, 5, .atLeast⟩ : RatioThreshold) := by decide +kernel

private theorem approvalThreshold64_eq :
    approvalThreshold64 = atLeastTwoThirds := by decide +kernel

private theorem ordinaryThreshold64_eq :
    ordinaryThreshold64 = strictHalf := by decide +kernel

example (signed total : Nat) :
    proposalThreshold64.meets signed total = decide (total ≤ 5 * signed) := by
  rw [proposalThreshold64_eq]
  change decide (1 * total ≤ 5 * signed) = _
  rw [Nat.one_mul]

example (yes total : Nat) :
    approvalThreshold64.meets yes total = decide (2 * total ≤ 3 * yes) := by
  rw [approvalThreshold64_eq]
  rfl

example (yes total : Nat) :
    ordinaryThreshold64.meets yes total = decide (total < 2 * yes) := by
  rw [ordinaryThreshold64_eq]
  change decide (1 * total < 2 * yes) = _
  rw [Nat.one_mul]


-- Identical counts can satisfy a proposal but fail adoption. A stale source
-- has no applicable rule, distinct from unknown evidence under an active rule.
private def votingRule := (amendment.retainedBinding .amended2018).get (by decide +kernel)
private def checkVotes : Terminology.QueryContext amendment.model.Shape
    (Option (Nat × Nat)) Nat (FactStatus × FactStatus) :=
  ⟨votingRule.model.reading, fun _ _ _ => true, fun _ _ _ _ => true,
    fun rule _ tally =>
      some (proposalAt64 motion64 (committeeProof64 motion64 .negated)
              (signatures64 motion64 tally) rule.proposalFrame,
            voteAt64 motion64 legislature64
              (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ tally) rule.adoptionFrame)⟩
#guard
  let ask := fun date tally => votingRule.queryUseAt checkVotes article64.sourceWindow
    TemporalValidity.dateClock date tally
  ask 20180310 (some (2, 3)) == none &&
    ask 20180311 (some (2, 3)) == some (.established, .established) &&
    ask 20180311 (some (1, 5)) == some (.established, .negated) &&
    ask 20180311 none == some (.undetermined, .undetermined) &&
    ask 20180311 (some (4, 3)) == some (.undetermined, .undetermined) &&
    ask 20180311 (some (1, 2)) == some (.established, .negated)

-- A hypothetical strict adoption threshold affects only this occurrence.
private def strictVote : Terminology.Candidate amendment.model.Shape :=
  ⟨votingRule.inherited.term, `strictVote, fun _ =>
    { votingRule.model.expected with adoptionFrame := strictBoundary64 votingRule.model.expected.adoptionFrame ``amendment.voteComparator }⟩
private def strictProposal : Terminology.Candidate amendment.model.Shape :=
  ⟨votingRule.inherited.term, `strictProposal, fun _ =>
    { votingRule.model.expected with proposalFrame := strictBoundary64 votingRule.model.expected.proposalFrame ``amendment.proposalComparator }⟩
-- Use separately checked, closed source witnesses. No open candidate
-- proof re-normalizes the full retained source or repeats it inside #guard.
private abbrev boundVoteContext := { checkVotes with reading := votingRule.model.reading }

private theorem actualAtTwoThirds64 :
    boundVoteContext.evaluate (votingRule.inherited.bind boundVoteContext.reading).expected
      20180311 (some (2, 3)) = some (.established, .established) := by decide +kernel

private theorem strictAtTwoThirds64 :
    boundVoteContext.evaluate (strictVote.bind boundVoteContext.reading).expected
      20180311 (some (2, 3)) = some (.established, .negated) := by decide +kernel

private theorem actualAtOneFifth64 :
    boundVoteContext.evaluate (votingRule.inherited.bind boundVoteContext.reading).expected
      20180311 (some (1, 5)) = some (.established, .negated) := by decide +kernel

private theorem strictAtOneFifth64 :
    boundVoteContext.evaluate (strictProposal.bind boundVoteContext.reading).expected
      20180311 (some (1, 5)) = some (.negated, .negated) := by decide +kernel

private theorem strictVoteWitness64 :
    boundVoteContext.Distinguishes votingRule.inherited strictVote 20180311 (some (2, 3)) := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_⟩
  rw [actualAtTwoThirds64, strictAtTwoThirds64]
  change (FactStatus.established, FactStatus.established) ≠
    (FactStatus.established, FactStatus.negated)
  decide

private theorem strictProposalWitness64 :
    boundVoteContext.Distinguishes votingRule.inherited strictProposal 20180311 (some (1, 5)) := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_⟩
  rw [actualAtOneFifth64, strictAtOneFifth64]
  change (FactStatus.established, FactStatus.negated) ≠
    (FactStatus.negated, FactStatus.negated)
  decide

#guard
  let ask := fun date tally choice => votingRule.queryUseAt checkVotes article64.sourceWindow
    TemporalValidity.dateClock date tally choice
  let strict := fun day tally => ask day tally
    (some ⟨strictVote, 20180311, some (2, 3), strictVoteWitness64⟩)
  let strictAtProposal := fun tally => ask 20180311 tally
    (some ⟨strictProposal, 20180311, some (1, 5), strictProposalWitness64⟩)
  strictAtProposal (some (1, 5)) == some (.negated, .negated) &&
    strictAtProposal (some (2, 3)) == some (.established, .established) &&
    strict 20180311 (some (2, 3)) == some (.established, .negated) &&
    strict 20180311 (some (1, 5)) == some (.established, .negated) &&
    strict 20180311 (some (3, 4)) == some (.established, .established) &&
    strict 20180310 (some (2, 3)) == none &&
    strict 20180311 none == some (.undetermined, .undetermined) &&
    ask 20180311 (some (2, 3)) none == some (.established, .established)

open CnLaw.Semantics.Constitution.StateInstitution CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.EffectVerification

-- Only the first item supplies this action on this object. Duplicating the
-- grant, adding a condition or selecting oversight must not pass this check.
#guard powers.amendment == ⟨"cn.action.amendConstitution"⟩
#guard (powers.modelAt .amended2018).any fun law =>
  let a := law.expected
  let find := fun items => { a with items }.simpleGrant? .power powers.amendment amendment.constitution
  match a.items with
  | (address, .governed [clause]) :: _ =>
    find a.items == some "（一）" && (find (a.items ++ a.items)).isNone &&
    (find [(address, .governed [{ clause with conditions := [clause.target] }])]).isNone &&
    (find [(address, .governed [{ clause with actions := [powers.oversight] }])]).isNone &&
    (a.simpleGrant? .power powers.amendment motion64).isNone &&
    (a.simpleGrant? .right powers.amendment amendment.constitution).isNone
  | _ => false

private def mandate64 (edition : Edition) (day : Nat) :=
  (popularSovereignty.retainedBinding edition).bind fun root =>
  (powers.retainedBinding edition).bind fun grant =>
  let origin := Authorization.Origin.mk popularSovereignty.state popularSovereignty.holder root.model.reading.source
  grant.directPowerAt origin article62.sourceWindow TemporalValidity.dateClock day
    powers.amendment amendment.constitution
    (fun _ (matter : ObjectId) => FactStatus.ofBool (matter == motion64))

#guard [(Edition.enacted1982,19821204),(.amended1988,19880412),(.amended1993,19930329),
    (.amended1999,19990315),(.amended2004,20040314),(.amended2018,20180311)].all fun (edition, day) =>
  (mandate64 edition day).any fun (address, chain) =>
    address == "（一）" && chain.power.expected.1 == ⟨"cn-npc"⟩ &&
    (mandate64 edition (day - 1)).isNone

private def applicable64 (source : LawSource.SourceText) (day : Nat) :=
  FactStatus.ofBool (article2.sourceInForceAt TemporalValidity.dateClock day source ||
    article62.sourceInForceAt TemporalValidity.dateClock day source)
private abbrev Act64 := Occurrence Nat Unit ObjectId Nat ObjectId
private def act64 (key day : Nat) (body action : ObjectId) : Act64 :=
  ⟨key, fun _ => some body, action, (· = day)⟩

private def checkAdoption64 (event : Act64) (day : Nat) (matter : ObjectId)
    (count : Option (Nat × Nat)) (proof : FactStatus) := do
  let (_, chain) ← mandate64 .amended2018 day
  votingRule.queryUseAt
    ⟨votingRule.model.reading, fun _ _ _ => true, fun _ _ _ _ => true, fun rule instant request =>
      match event.participants () with
      | none => some FactStatus.undetermined
      | some actor =>
        some (authorized chain popularSovereignty.state applicable64 () amendment.adopt
        (fun e _ _ => if e.id == 2 then proof else .undetermined) event instant request |>.and
          (voteAt64 request (.object actor)
            (tallies64 motion64 ⟨"cn.constitution.art64.revision"⟩ count) rule.adoptionFrame))⟩
    article64.sourceWindow TemporalValidity.dateClock day matter

#guard
  let vote := act64 2 20180312 ⟨"cn-npc"⟩ amendment.adopt
  let assess := fun event => checkAdoption64 event 20180312 motion64
  let enough := some (8,12)
  assess vote enough .established == some .established &&
    assess vote (some (7,12)) .established == some .negated &&
    assess vote none .established == some .undetermined &&
    assess vote enough .undetermined == some .undetermined &&
    assess { vote with id := 3 } enough .established == some .undetermined &&
    assess { vote with participants := fun _ => some ⟨"cn-npcsc"⟩ } enough .established == some .negated &&
    assess { vote with action := amendment.propose } enough .established == some .negated &&
    checkAdoption64 vote 20180312 another64 enough .established == some .negated &&
    (checkAdoption64 vote 20180310 motion64 enough .established).isNone

private def propose64 (event : Act64) (day : Nat) (matter : ObjectId) :=
  if event.action != amendment.propose || event.participants () != some ⟨"cn-npcsc"⟩ then FactStatus.negated
  else (votingRule.queryUseAt
    ⟨votingRule.model.reading, fun _ _ _ => true, fun _ _ _ _ => true, fun rule _ request =>
      some (proposalAt64 request (committeeProof64 motion64 .established) (signatures64 motion64 none) rule.proposalFrame)⟩
    article64.sourceWindow TemporalValidity.dateClock day matter).getD .undetermined

private def adopt64 (event : Act64) (day : Nat) (matter : ObjectId) :=
  (checkAdoption64 event day matter (some (8,12)) .established).getD .undetermined

private def first64 := act64 1 20180311 ⟨"cn-npcsc"⟩ amendment.propose
private def second64 := act64 2 20180312 ⟨"cn-npc"⟩ amendment.adopt
#guard propose64 first64 20180311 motion64 == .established &&
  propose64 first64 20180310 motion64 == .undetermined &&
  propose64 first64 20180311 another64 == .undetermined &&
  adopt64 second64 20180312 motion64 == .established

-- The evidence above checks the step results. These structural implications
-- hold independently of their computation and of any later commencement rule.
example : ¬ Performed [propose64, adopt64] motion64 [second64, first64] := by
  intro h
  have bad := (List.pairwise_cons.mp h.1.2.2).1 first64 (by simp) 20180312 20180311 rfl rfl
  exact (by decide : ¬ (20180312 : Nat) < 20180311) bad

example : ¬ Performed [propose64, adopt64] motion64 [second64] :=
  fun h => (by decide : (2 : Nat) ≠ 1) h.2.2.1

example : ¬ EffectiveAt [propose64, adopt64] (fun _ _ => .undetermined) motion64
    [first64, second64] 20180313 :=
  fun h => (by decide : FactStatus.undetermined ≠ .established) h.2.2

example (propose64 adopt64 : Act64 → Nat → ObjectId → FactStatus)
    (proposal : propose64 first64 20180311 motion64 = .established)
    (approval : adopt64 second64 20180312 motion64 = .established) :
    Performed [propose64, adopt64] motion64 [first64, second64] := by
  refine ⟨?_, by decide, rfl, ?_⟩
  · simp [Occurrence.inSequence, Occurrence.strictlyBefore, first64, second64, act64]
  · intro pair member t occurs
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change t = 20180311 at occurs
      subst t; exact proposal
    · change t = 20180312 at occurs
      subst t; exact approval

-- Same completed procedure and query instant, different publication evidence.
-- These are schematic events, not a chronology of any historical vote.
private def commencement64 (publication : Option ObjectId) (matter : ObjectId) (_ : Nat) :=
  match publication with
  | none => FactStatus.undetermined
  | some cited => FactStatus.ofBool (cited == matter)

example (done : Performed [propose64, adopt64] motion64 [first64, second64]) :
    EffectiveAt [propose64, adopt64] (commencement64 (some motion64)) motion64 [first64, second64] 20180313 ∧
    ¬ EffectiveAt [propose64, adopt64] (commencement64 none) motion64 [first64, second64] 20180313 ∧
    ¬ EffectiveAt [propose64, adopt64] (commencement64 (some another64)) motion64 [first64, second64] 20180313 := by
  refine ⟨⟨done, ?_, rfl⟩, fun h => ?_, fun h => ?_⟩
  · intro event member t occurs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change t = 20180311 at occurs
      subst t; decide
    · change t = 20180312 at occurs
      subst t; decide
  · exact (by decide : FactStatus.undetermined ≠ .established) h.2.2
  · exact (by decide : FactStatus.negated ≠ .established) h.2.2

-- A date alone cannot establish strict order between two same-day acts.
example (a b : Act64) (day : Nat) (ha : a.occursAt day) (hb : b.occursAt day) :
    ¬ Occurrence.strictlyBefore a b :=
  fun earlier => Nat.lt_irrefl day (earlier day day ha hb)

CNLAW-END-TESTS -/

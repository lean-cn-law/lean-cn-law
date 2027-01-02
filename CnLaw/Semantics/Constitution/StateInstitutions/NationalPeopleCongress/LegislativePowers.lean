import CnLaw.Kernel.Syntax.Tree.Collective
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.Quantitative.VotingEvidence
import CnLaw.Kernel.Metadata.Declarations
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PowerVocabulary
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«064-CongressVoting»
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.Constitution
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Kernel.Syntax.Tree.Threshold

/-!
# 全国人民代表大会立法职权、修宪提议与表决（宪法第62条第1—3项、第64条）

法源：2018年3月11日修正文本，见 https://www.cac.gov.cn/2018-03/22/c_1122572643.htm。

1. 第62条第1—3项：明确全国人大修改宪法、监督宪法实施、制定与修改基本法律的职权。
   这里的职权归属不是排他性判断；常委会的有关职权另见第67条。
2. 第64条第1款：修宪提议是常委会提出或者五分之一以上代表提议的析取条件；
   通过则另须全体代表三分之二以上赞成。两者不能相互替代。
3. 第64条第2款：法律和其他议案须全体代表过半数通过，恰好一半不满足。

计数口径：total 为全体代表数而非实到代表数，yes 为赞成票；
通过整数乘法表示法定比例，避免整数除法截断。模型拒绝零分母及超过总人数的票数。
不判断会议出席门槛、具体基本法律性质、代表资格、票数真实性、程序其他要求或议案生效。
原文与解释绑定是可追溯的建模依据，不代表已取得法定有权解释。

## 计算及可核验的结论
第64条第一款的提议是机关提出与代表比例条件的析取，通过则是另一法律条件；分母均按该条所定全体代表而非出席者。
第二款的过半数为严格不等式，不能改作半数以上。计数口径只有在总数非零且赞成票合法范围时才成立。
当前第一款修宪通过门槛在真实 Norm 的完整引句中保留，但并未成为该记录的结构化通过字段，因此独立对照明确区分引句见证和结构字段。
普通议案的半数边界实际模型变异已由核验发现；不由这些计算得出会议已达到出席要求或议案已经生效。
-/
namespace CnLaw.Semantics.Constitution.LegislativePowers

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CongressVoting

/-! ## 第62条第1—3项：立法及监督职权 -/

open CnLaw.Syntax CnLaw.Objects CnLaw.VotingThreshold
/- 此处识别本条明列的职权主体。第67条另行规定常委会的监督权；议案是否属于基本法律须另行认定。 -/

open CnLaw.Syntax.Static
open GeneralPrinciple StateInstitution

/-- Only the three listed legislative items are in this interpretation.
The actor is supplied by the actual introductory clause. -/
@[legal_auxiliary "Independent projection of checked legislative items, clause arguments and common subject"]
structure LegislativeScope where
  actor : ObjectId
  actions : List Function
  pairs : List (Function × BasicLawClass)

@[legal_auxiliary "Read the selected legislative powers once for both lookup and independent review"]
def legislativeScope (e : Edition) : Option LegislativeScope := do
  let db ← ((CnLaw.Syntax.Static.Corpus.registryFor CnLaw.Generated.Corpus.Constitution.archive CnLaw.Semantics.Constitution.articlePreparedWindows.referenceFor?) [article1,article2,article62]).toOption
  let s ← (db.atEdition (article62.key `powers) e).toOption
  let items := (← (query s `powers.items).toOption).cursor
  let item := fun n => (items.powerItem (.sentence "1" 1 [n])).toOption
  let first ← item 1
  let actor ← (← first.subject).objectId.toOption
  let action := fun (x : PowerItem s) (name : Lean.Name) => do
    let exercise ← (x.action name).toOption
    Function.ofObjectId (← exercise.action.identity)
  let amend ← action first `powers.amendment
  let oversee ← action (← item 2) `powers.oversight
  let basic ← item 3
  let enact ← (basic.action `powers.enact).toOption
  let revise ← (basic.action `powers.amendBasic).toOption
  let [target] := enact.arguments | none
  guard (revise.arguments.map (·.id) == [target.id])
  let group ← (← target.role .nmod).projectedGroup
  let classes ← group.members.mapM fun m => do
    BasicLawClass.ofObjectId (← (← m.nominalHead.toOption).identity)
  let actions ← [enact,revise].mapM fun ex => do Function.ofObjectId (← ex.action.identity)
  return ⟨actor,amend :: oversee :: actions,classes.flatMap fun c => actions.map (·,c)⟩

@[legal_model] def legislativePowerHolder (action : Function) : Option OrgId := do
  let scope ← legislativeScope .amended2018
  guard (scope.actions.contains action)
  return scope.actor

@[deprecated legislativePowerHolder (since := "2026-12-20"), legal_auxiliary "旧查询入口转发到正式条文派生模型"]
abbrev holder : Function → Option OrgId := legislativePowerHolder


@[legal_model] def legislativeFunctionsModelBinding :=
  CnLaw.LegalModel.mk
    { source := (editionFamily.source .amended2018 62 "1.1" "（一）修改宪法；"), methods := [.literal]
      conclusion := "全国人大修改宪法、监督实施，并制定修改基本法律。"
      scopeNote := "基本法律性质和具体程序须另查。"
      supporting := [⟨(editionFamily.source .amended2018 62 "1.2" "（二）监督宪法的实施；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(editionFamily.source .amended2018 62 "1.3" "（三）制定和修改刑事、民事、国家机构的和其他的基本法律；"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((legislativePowerHolder))

/-! ## 第64条：修宪提议与不同议案的表决（第一款法源复用） -/

/-! ### 修宪提议 -/

/-- Resolve the fixed source before accepting any external vote counts. -/
private structure VotingSource where
  text : CnLaw.LawSource.SourceText
  threshold : RatioThreshold
  alternative : Bool

private def votingSource (owner field : Lean.Name) : Option VotingSource := do
  let db ← ((CnLaw.Syntax.Static.Corpus.registryFor CnLaw.Generated.Corpus.Constitution.archive CnLaw.Semantics.Constitution.articlePreparedWindows.referenceFor?) [article64]).toOption
  let s ← (db.atEdition (article64.key owner) .amended2018).toOption
  let word := fun name => (query s (owner ++ name)).toOption.map (·.cursor)
  let frame ← word field
  let verb ← frame.head
  match ← frame.countSyntax.toOption with
  | .alternative institution voters ratio =>
    guard (verb.id == (← word `propose).id)
    guard ((← institution.nominalHead.toOption).id == (← word `committee).id)
    guard ((← voters.nominalHead.toOption).id == (← word `proposingDeputy).id)
    return ⟨s.record.site.source,ratio.value,true⟩
  | .ballot actor vote =>
    guard (verb.id == (← word `adopt).id && actor.id == (← word `congress).id)
    guard ((← vote.base.nominalHead.toOption).id == (← word `voteDeputy).id)
    guard (vote.population == .whole)
    return ⟨s.record.site.source,vote.threshold.value,false⟩

/-- Checking one observed projection also certifies existence. Subsequent
open arithmetic proofs do not normalize source selection again. -/
private def certifiedVote (input : Option VotingSource) (t : RatioThreshold) (choice : Bool)
    (checked : input.map (fun v => (v.threshold,v.alternative)) = some (t,choice)) :
    { v : VotingSource // v.threshold = t ∧ v.alternative = choice } := by
  cases input with
  | none => simp at checked
  | some v =>
    exact ⟨v,by simpa using checked⟩

private def proposalCriterion64 :=
  certifiedVote (votingSource `amendment `proposalFrame) ⟨1,5,.atLeast⟩ true (by decide +kernel)

private def amendedVoteCriterion64 :=
  certifiedVote (votingSource `amendment `adoptionFrame) ⟨2,3,.atLeast⟩ false (by decide +kernel)

private def ordinaryVoteCriterion64 :=
  certifiedVote (votingSource `ordinaryMotion `adoptionFrame) ⟨1,2,.strictlyMore⟩ false (by decide +kernel)

private theorem proposalAlternative : proposalCriterion64.val.alternative :=
  proposalCriterion64.property.2

private def proposalChoiceStatus (institution countStatus : FactStatus) : Option FactStatus :=
  if proposalCriterion64.val.alternative then some (institution.or countStatus) else none

private theorem proposalChoiceStatus_eq (institution countStatus : FactStatus) :
    proposalChoiceStatus institution countStatus = some (institution.or countStatus) := by
  simp [proposalChoiceStatus, proposalAlternative]

private theorem proposalThreshold_eq :
    proposalCriterion64.val.threshold = (⟨1, 5, .atLeast⟩ : RatioThreshold) :=
  proposalCriterion64.property.1

private theorem amendedVoteThreshold_eq :
    amendedVoteCriterion64.val.threshold = (⟨2, 3, .atLeast⟩ : RatioThreshold) :=
  amendedVoteCriterion64.property.1

private theorem ordinaryVoteThreshold_eq :
    ordinaryVoteCriterion64.val.threshold = (⟨1, 2, .strictlyMore⟩ : RatioThreshold) :=
  ordinaryVoteCriterion64.property.1

/-- 第64条的修宪提议与临时会议提议虽可复用比例计算，法律事件各异。首项输入指常委会实际提出修宪提议。
常委会提出修宪可满足提议条件，独立代表路径要求总人数正、提议人数合法且五倍提议人数不小于总数；不要求两个路径同时满足。 -/
@[legal_model] def amendmentProposalForCounts (committeeProposes : Bool) (deputies total : Nat) : Bool :=
  proposalChoiceStatus (FactStatus.ofBool committeeProposes)
    (proposalCriterion64.val.threshold.status (some (deputies,total))) == some .established

/-- Exact source-certified reduction to arithmetic for all observed counts.
The closed source certificate proves the native alternative geometry;
this theorem does not need to normalize article syntax with open counts. -/
theorem amendmentProposalForCounts_eq (committeeProposes : Bool) (deputies total : Nat) :
    amendmentProposalForCounts committeeProposes deputies total =
      (committeeProposes || (total > 0 && deputies ≤ total && total ≤ deputies * 5)) := by
  unfold amendmentProposalForCounts
  rw [proposalChoiceStatus_eq, proposalThreshold_eq]
  cases committeeProposes <;> by_cases pos : 0 < total <;>
    by_cases bound : deputies ≤ total <;> by_cases votes : total ≤ 5 * deputies <;>
    simp [RatioThreshold.status, RatioThreshold.valid, RatioThreshold.meets,
      FactStatus.ofBool, FactStatus.or, NumericComparison.test, pos, bound, votes, Nat.mul_comm deputies 5]

@[deprecated amendmentProposalForCounts (since := "2026-12-20"),
  legal_auxiliary "旧的计数参数转发到第六十四条的正式提议模型"]
abbrev amendmentProposal (committeeProposes : Bool) (deputies total : Nat) : Bool :=
  amendmentProposalForCounts committeeProposes deputies total


@[legal_model] def amendmentProposalModelBinding :=
  CnLaw.LegalModel.mk
    { source := proposalCriterion64.val.text, methods := [.literal]
      conclusion := "常委会提出或五分之一以上代表提议修宪。"
      scopeNote := "分母为全体代表，提议与表决通过分开。" }
    amendmentProposalForCounts

/-! ### 表决通过 -/

/-- 第64条两种表决事项的分类，其通过门槛不同。 -/
@[legal_model, legal_non_action] inductive Motion where
  | constitutionalAmendment | lawOrOtherBill
  deriving DecidableEq, Repr

/-- 只核对人大赞成票门槛。修宪允许恰好三分之二；普通议案须严格超过一半。
机关、票数计数及分母的真实性由调用方核定。
motion 决定严格或包含等号的门槛；actor 须为全国人大，yes 不超过正的 total。模型只核验赞成票规则，不含会议法定人数。 -/
@[legal_model] def voteAcceptedForCounts (motion : Motion) (actor : OrgId) (yes total : Nat) : Bool :=
  some actor == orgIdOfBody .npc && total > 0 && yes ≤ total &&
    match motion with
    | .constitutionalAmendment => amendedVoteCriterion64.val.threshold.meets yes total
    | .lawOrOtherBill => ordinaryVoteCriterion64.val.threshold.meets yes total

@[deprecated voteAcceptedForCounts (since := "2026-12-20"),
  legal_auxiliary "旧的计数参数转发到第六十四条的正式表决模型"]
abbrev adoptedByVote (motion : Motion) (actor : OrgId) (yes total : Nat) : Bool :=
  voteAcceptedForCounts motion actor yes total


@[legal_model] def adoptionVoteModelBinding :=
  CnLaw.LegalModel.mk
    { source := amendmentProposalModelBinding.reading.source, methods := [.literal]
      conclusion := "修宪须全体代表三分之二以上，法律及其他议案须全体代表过半数。"
      scopeNote := "只核验赞成票法定门槛，不等于会议出席条件或程序合法。"
      supporting := [⟨ordinaryVoteCriterion64.val.text,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((voteAcceptedForCounts))

@[legal_model] def motionTypes : CnLaw.LegalModel (List Motion) :=
  CnLaw.LegalModel.mk adoptionVoteModelBinding.reading [.constitutionalAmendment,.lawOrOtherBill]

@[legal_model] def motionTypeMapping : CnLaw.LegalModel.EnumerationMapping motionTypes :=
  { entries := [("宪法的修改",[.constitutionalAmendment]), ("法律和其他议案",[.lawOrOtherBill])] }


open CnLaw.LegalModel
open CnLaw.VotingThreshold

/-! ### 第64条：分别核验修宪提议、普通议案赞成票及真实 Norm 漏抽
使用共享比例值表达法定门槛，现有 voteAcceptedForCounts 仍为独立的全体代表
赞成票判断，不引入出席门槛或任何人数扣减。 -/

@[legal_model, legal_non_action] inductive AmendmentProposer where
  | standingCommittee | deputies (ratio : RatioThreshold)
  deriving DecidableEq

@[legal_model] def amendmentProposerAlternatives : CnLaw.LegalModel (List AmendmentProposer) :=
  ⟨amendmentProposalModelBinding.reading,[.standingCommittee,.deputies proposalCriterion64.val.threshold]⟩

@[legal_model] def amendmentProposerMapping : EnumerationMapping amendmentProposerAlternatives :=
  { entries := [("宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议",
    [.standingCommittee,.deputies ⟨1,5,.atLeast⟩])]
    termsPresent := by simp
    complete := by
      change [AmendmentProposer.standingCommittee, .deputies ⟨1, 5, .atLeast⟩].Perm
        [.standingCommittee, .deputies proposalCriterion64.val.threshold]
      rw [proposalThreshold_eq] }

@[norm_projection] def amendmentProposerProjection : EnumerationProjection amendmentProposerAlternatives :=
  { relation := .procedure,focus := .subject "提议修改宪法",prerequisites := [],quantityConstraint := some "五分之一以上"
    auditModelOmissions := true,decode := fun text => amendmentProposerMapping.decode ("宪法的修改，由" ++ text ++ "提议") }

/-- 第64条赞成票的法定比例，基数为全体代表。共享计算本身没有法律
分母；这里约定基数恰为全体法定代表数，不能扣减或换成出席人数。 -/
@[legal_model] def adoptionThreshold : Motion → RatioThreshold
  | .constitutionalAmendment => amendedVoteCriterion64.val.threshold
  | .lawOrOtherBill => ordinaryVoteCriterion64.val.threshold

@[legal_model] def adoptionThresholdBinding : CnLaw.LegalModel (Motion → RatioThreshold) :=
  ⟨adoptionVoteModelBinding.reading,adoptionThreshold⟩

theorem adoptedByVote_matches_threshold (motion : Motion) (actor : OrgId) (yes total : Nat) :
    voteAcceptedForCounts motion actor yes total =
      (some actor == orgIdOfBody .npc && total > 0 && yes ≤ total &&
        (adoptionThreshold motion).meets yes total) := by
  cases motion <;> rfl

/-- 以全体十二名代表作同一分母，分别核验严格过半与包含等号的三分之二。
这里没有出席人数参数，不能把不足票数用减少出席分母补足。
计数有效性已由通用阈值等价定理覆盖，不再复制通用输入防护算例。 -/
example : voteAcceptedForCounts .lawOrOtherBill npcOrgId 6 12 = false ∧
    voteAcceptedForCounts .lawOrOtherBill npcOrgId 7 12 = true ∧
    voteAcceptedForCounts .constitutionalAmendment npcOrgId 7 12 = false ∧
    voteAcceptedForCounts .constitutionalAmendment npcOrgId 8 12 = true := by
  simp only [adoptedByVote_matches_threshold, adoptionThreshold, amendedVoteThreshold_eq,
    ordinaryVoteThreshold_eq]; decide

/-- 提议与通过不能相互替代：常委会路径独立成立，代表路径须达到全体五分之一。
这个算例只检查已核定的提议事实；不将提议成立推出修宪已通过。 -/
example : amendmentProposalForCounts true 0 12 = true ∧
    amendmentProposalForCounts false 2 12 = false ∧
    amendmentProposalForCounts false 3 12 = true := by
  simp only [amendmentProposalForCounts_eq]; decide

@[legal_model] def ordinaryMotionVote : CnLaw.LegalModel (List (Motion × RatioThreshold)) :=
  ⟨{ source := ordinaryVoteCriterion64.val.text
     methods := [.literal],conclusion := "法律和其他议案须全体代表过半数通过。"
     scopeNote := "严格超过一半，不含出席人数门槛，不以实到人数替代全体。" },
    [(.lawOrOtherBill,adoptionThreshold .lawOrOtherBill)]⟩

@[legal_model] def ordinaryMotionVoteMapping : EnumerationMapping ordinaryMotionVote :=
  { entries := [("法律和其他议案由全国人民代表大会以全体代表的过半数通过",[(.lawOrOtherBill,⟨1,2,.strictlyMore⟩)])]
    complete := by
      change [(Motion.lawOrOtherBill, (⟨1, 2, .strictlyMore⟩ : RatioThreshold))].Perm
        [(.lawOrOtherBill, ordinaryVoteCriterion64.val.threshold)]
      rw [ordinaryVoteThreshold_eq] }

@[norm_projection] def ordinaryMotionVoteProjection : EnumerationProjection ordinaryMotionVote :=
  { relation := .procedure,actor := "全国人民代表大会",prerequisites := [],quantityConstraint := some "过半数"
    decode := fun text => do
      guard (text == "以全体代表的过半数通过法律和其他议案")
      ordinaryMotionVoteMapping.decode "法律和其他议案由全国人民代表大会以全体代表的过半数通过" }

/-- 修宪通过门槛虽在真实引句中明示，当前实际抽取只给出提议路径。
保留独立法源与比例映射，不能用提议投影替代表决通过核验。 -/
@[legal_model] def constitutionalAmendmentVote : CnLaw.LegalModel (List (Motion × RatioThreshold)) :=
  ⟨adoptionThresholdBinding.reading,[(.constitutionalAmendment,adoptionThreshold .constitutionalAmendment)]⟩

@[legal_model] def constitutionalAmendmentVoteMapping : EnumerationMapping constitutionalAmendmentVote :=
  { entries := [("并由全国人民代表大会以全体代表的三分之二以上的多数通过",[(.constitutionalAmendment,⟨2,3,.atLeast⟩)])]
    complete := by
      change [(Motion.constitutionalAmendment, (⟨2, 3, .atLeast⟩ : RatioThreshold))].Perm
        [(.constitutionalAmendment, amendedVoteCriterion64.val.threshold)]
      rw [amendedVoteThreshold_eq] }

end CnLaw.Semantics.Constitution.LegislativePowers

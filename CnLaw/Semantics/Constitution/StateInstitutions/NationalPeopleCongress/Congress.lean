import CnLaw.Kernel.LawSource.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.NumericBounds
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 1982年宪法（2018年修正文本）第59条、第60条第一、二款、第61条第一、二款、
第62条第七项。法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.Congress

/-! ## 已核对法源 -/

@[legal_source] def source2018Art59p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨59,0⟩,"1"⟩
  quotation := "全国人民代表大会由省、自治区、直辖市、特别行政区和军队选出的代表组成。各少数民族都应当有适当名额的代表。"

@[legal_source] def source2018Art59p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨59,0⟩,"2"⟩
  quotation := "全国人民代表大会代表的选举由全国人民代表大会常务委员会主持。"

@[legal_source] def source2018Art61p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨61,0⟩,"1"⟩
  quotation := "全国人民代表大会会议每年举行一次，由全国人民代表大会常务委员会召集。如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议，可以临时召集全国人民代表大会会议。"

@[legal_source] def source2018Art61p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨61,0⟩,"2"⟩
  quotation := "全国人民代表大会举行会议的时候，选举主席团主持会议。"

@[legal_source] def source2018Art62p1Item7 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（七）选举国家监察委员会主任；"

@[legal_source] def source2018Art60p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨60,0⟩,"1"⟩
  quotation := "全国人民代表大会每届任期五年。"

@[legal_source] def source2018Art60p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨60,0⟩,"2"⟩
  quotation := "全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举。如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。在非常情况结束后一年内，必须完成下届全国人民代表大会代表的选举。"


open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 法源声明 -/

@[legal_source] def minorityRepresentationSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨59,0⟩,"1"⟩
  quotation := "各少数民族都应当有适当名额的代表。"

@[legal_source] def ordinaryElectionSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨60,0⟩,"2"⟩
  quotation := "全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举。"

/-- 第59条第一款列举的代表选出单位。代表具体名额、选举资格与程序另依法律确定。 -/
inductive ElectingUnit where
  | province | autonomousRegion | municipality | specialAdministrativeRegion | armedForces
  deriving DecidableEq, Repr

@[legal_model] def electingUnits : List ElectingUnit :=
  [.province, .autonomousRegion, .municipality, .specialAdministrativeRegion, .armedForces]

/-- 主持全国人大代表选举、召集会议、选举国家监察委员会主任的机关。 -/
inductive Function where
  | presideDeputyElection | conveneSession | electSessionPresidium | electSupervisionDirector
  deriving DecidableEq, Repr

@[legal_model] def Function.holder : Function → OrgId
  | .presideDeputyElection | .conveneSession => npcscOrgId
  | .electSessionPresidium | .electSupervisionDirector => npcOrgId

/-- 第61条第二款。主席团须由正在举行会议的全国人大选出，主持本次会议。 -/
@[legal_model] def presidiumMayChair (elector : OrgId) (inSession electedForSession : Bool) : Bool :=
  elector == Function.electSessionPresidium.holder && inSession && electedForSession

/-- 第60条第一款的通常届期，以年计。第二款的非常情况延任见下文。 -/
@[legal_model] def ordinaryTermYears : Nat := 5

/-- 第61条第一、二款的两条临时召集路径。输入人数为已核定的全体代表数及提议人数。
本谓词只确认召集条件，不断言会议已经召开。 -/
@[legal_model] def extraordinaryGround (committeeDeemsNecessary : Bool) (proposers total : Nat) : Prop :=
  committeeDeemsNecessary = true ∨ (0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers)

theorem proposalGround_iff (proposers total : Nat) :
    extraordinaryGround false proposers total ↔
      0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers := by
  simp [extraordinaryGround]

open CnLaw.Semantics.ComparisonConditions CnLaw.TimePeriod

/-- 赞成票以全体常委会组成人员为分母，包括未出席者。 -/
@[legal_model] def extensionVoteBound (members : Nat) : Bound :=
  ⟨.ge, 2 * members, .count, ⟨"常委会全体组成人员", "赞成票乘三与全体人数乘二比较"⟩⟩

/-- 推迟选举并延长本届任期的事实条件是非常情况确实导致选举无法进行。 -/
@[legal_model] def mayExtendTerm (actor : OrgId) (exceptionPreventsElection : Bool) (yes members : Nat) : Bool :=
  actor == npcscOrgId && exceptionPreventsElection && members > 0 && yes ≤ members &&
    (extensionVoteBound members).holds (3 * yes)

theorem mayExtendTerm_iff (actor : OrgId) (blocked : Bool) (yes members : Nat) :
    mayExtendTerm actor blocked yes members = true ↔
      actor = npcscOrgId ∧ blocked = true ∧ 0 < members ∧ yes ≤ members ∧ 2 * members ≤ 3 * yes := by
  simp [mayExtendTerm, extensionVoteBound, Bound.holds, and_assoc]
  intros; exact decide_eq_true_iff

/-- 日期计算约定：不计非常情况结束当天，一年期限末日计入，遇月末按日历截取。节假日顺延与非常情况何时结束另行判断。 -/
@[legal_model] def electionAfterEmergency (ended elected : Ymd) : Option Bool := do
  let deadline ← ended.addYearsClamped? 1
  guard elected.valid
  return ended.lt elected && elected.le deadline

/-- 第59条第一款第二句。调用方提供全部少数民族及对每一民族的外部认定；缺证时保留待定。 -/
@[legal_model] def minorityRepresentationSupported {Group : Type} (assessment : Group → FactStatus) : Prop :=
  ∀ group, assessment group = .established

/-- 第60条第二款通常选举。届满日和选举完成日由调用方提供。模型从届满日倒推两个日历月，遇月末截取，含截止日。 -/
@[legal_model] def ordinaryElectionTimely (expiry completed : Ymd) : Option Bool := do
  let cutoff ← expiry.subMonthsClamped? 2
  guard completed.valid
  return completed.le cutoff

/-! ## 法源与模型绑定 -/

/-- 用单一抽象群组检查本条认定接口，不预设现实群组名册或适当名额。 -/
@[law_binding] def minorityRepresentationBinding : CnLaw.LawSource.ValueBinding (FactStatus → Prop) :=
  .ofSource minorityRepresentationSource (fun assessment => minorityRepresentationSupported (fun _ : _root_.Unit => assessment))

@[law_binding] def ordinaryElectionBinding : CnLaw.LawSource.ValueBinding (Ymd → Ymd → Option Bool) :=
  .ofSource ordinaryElectionSource ordinaryElectionTimely


/-! ## 法源与实质模型绑定 -/

@[law_binding] def electingUnitsModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2018Art59p1 (electingUnits)

@[law_binding] def institutionFunctionsModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSources source2018Art59p2 [source2018Art61p1, source2018Art61p2, source2018Art62p1Item7] (Function.holder)

@[law_binding] def presidiumModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2018Art61p2 (presidiumMayChair)

@[law_binding] def congressTermModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2018Art60p1 (ordinaryTermYears)

@[law_binding] def extraordinarySessionModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2018Art61p1 (extraordinaryGround)

@[law_binding] def extensionVoteModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2018Art60p2 ((extensionVoteBound, mayExtendTerm))

@[law_binding] def electionAfterEmergencyModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2018Art60p2 (electionAfterEmergency)

end CnLaw.Semantics.Constitution.Congress

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.NumericBounds
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 形式化范围：中华人民共和国宪法第59—61条及第62条第七项（2018年文本）
- 第59条第一、二款：代表选出单位、少数民族适当名额及选举主持机关；配套2020年选举法第18条最低名额。
- 第60条第一、二款：通常届期、选举期限、非常情况延期及结束后的选举期限。
- 第61条第一、二款：临时召集条件及主持机关；第62条第七项：选举国家监察委员会主任的机关。
法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm
-/
namespace CnLaw.Semantics.Constitution.Congress

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.ComparisonConditions CnLaw.TimePeriod

/-! ## 共用类型（非独立法律判断） -/

/-- 第59条第一款列举的代表选出单位。代表具体名额、选举资格与程序另依法律确定。 -/
inductive ElectingUnit where
  | province | autonomousRegion | municipality | specialAdministrativeRegion | armedForces
  deriving DecidableEq, Repr

/-- 主持全国人大代表选举、召集会议、选举国家监察委员会主任的机关。 -/
inductive Function where
  | presideDeputyElection | conveneSession | electSessionPresidium | electSupervisionDirector
  deriving DecidableEq, Repr

/-! ## 第59条第一款：代表选出单位及少数民族适当名额 -/

@[legal_source] def source2018Art59p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨59,0⟩,"1"⟩
  quotation := "全国人民代表大会由省、自治区、直辖市、特别行政区和军队选出的代表组成。各少数民族都应当有适当名额的代表。"

@[legal_source] def minorityRepresentationSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨59,0⟩,"1"⟩
  quotation := "各少数民族都应当有适当名额的代表。"

@[legal_source] def electoralMinimumSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_02_002","2020-10-17",⟨18,0⟩,"1"⟩
  quotation := "人口特少的民族，至少应有代表一人。"

def electingUnitsReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art59p1
  methods := [.literal]
  status := .unverified
  conclusion := "列举的单位分别为省、自治区、直辖市、特别行政区和军队。"
  scopeNote := "仅确定代表选出单位种类，不决定详细名额、资格和选举程序。"

/-- 文义与体系解释：法定最低线不等同于开放的适当性判断。 -/
def minorityRepresentationReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := minorityRepresentationSource
  methods := [.literal,.systematic]
  status := .unverified
  conclusion := "适当名额是开放要求；配套法的有条件最低线不能单独推出总体适当。"
  scopeNote := "全国人大代表；配套法仅在相应版本适用且人口特少资格成立时提供最低线。"
  supporting := [⟨electoralMinimumSource, .companionNorm,
    "2020年选举法第18条的人口特少民族最低名额；不是适当名额的充分解释。"⟩]
  assumptions := ["模型仅消费逐群组的适当性认定，不以最低一席代替该认定。"]
  externalFacts := ["群组及其人口资格、实际席位、适当性认定和配套法的适用日期。"]

@[legal_model] def electingUnits : List ElectingUnit :=
  [.province, .autonomousRegion, .municipality, .specialAdministrativeRegion, .armedForces]

/-- 第59条第一款第二句。调用方提供全部少数民族及对每一民族的外部认定；缺证时保留待定。 -/
@[legal_model] def minorityRepresentationSupported {Group : Type} (assessment : Group → FactStatus) : Prop :=
  ∀ group, assessment group = .established

@[law_binding] def electingUnitsModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofModel ⟨electingUnitsReading, electingUnits⟩

/-- 用单一抽象群组检查本条认定接口，不预设现实群组名册或适当名额。 -/
@[law_binding] def minorityRepresentationBinding : CnLaw.LegalModel.ValueBinding (FactStatus → Prop) :=
  .ofModel ⟨minorityRepresentationReading, fun assessment => minorityRepresentationSupported (fun _ : _root_.Unit => assessment)⟩

/-! ### 模型回归 -/

example : electingUnits.contains .armedForces = true := by decide
example : ¬ minorityRepresentationSupported (fun _ : _root_.Unit => .undetermined) := by
  intro h
  cases h ()

/-! ## 第59条第二款、第61条第一二款、第62条第七项：共同机关职权模型 -/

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

def institutionFunctionsReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art59p2
  methods := [.literal]
  status := .unverified
  conclusion := "常委会主持代表选举、召集全国人大会议；全国人大选举主席团和国家监察委员会主任。"
  scopeNote := "分别限于各条明列的行为和机关，不推定相同机关拥有其他职权。"
  supporting := [⟨source2018Art61p1,.relatedProvision,"会议召集主体。"⟩, ⟨source2018Art61p2,.relatedProvision,"主席团选举。"⟩, ⟨source2018Art62p1Item7,.relatedProvision,"国家监察委员会主任选举。"⟩]

@[legal_model] def Function.holder : Function → OrgId
  | .presideDeputyElection | .conveneSession => npcscOrgId
  | .electSessionPresidium | .electSupervisionDirector => npcOrgId

@[law_binding] def institutionFunctionsModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofModel ⟨institutionFunctionsReading, Function.holder⟩

/-! ### 模型回归 -/

example : Function.presideDeputyElection.holder = npcscOrgId := rfl
example : Function.electSupervisionDirector.holder = npcOrgId := rfl

/-! ## 第60条第一款：通常届期 -/

@[legal_source] def source2018Art60p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨60,0⟩,"1"⟩
  quotation := "全国人民代表大会每届任期五年。"

def congressTermReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art60p1
  methods := [.literal]
  status := .unverified
  conclusion := "全国人大通常每届任期五年。"
  scopeNote := "届期长度，不断言实际起止日或排除法定延长。"

/-- 第60条第一款的通常届期，以年计。第二款的非常情况延任见下文。 -/
@[legal_model] def ordinaryTermYears : Nat := 5

@[law_binding] def congressTermModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofModel ⟨congressTermReading, ordinaryTermYears⟩

/-! ### 模型回归 -/

example : ordinaryTermYears = 5 := rfl

/-! ## 第60条第二款：通常选举期限、非常情况延任及结束后选举 -/

@[legal_source] def source2018Art60p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨60,0⟩,"2"⟩
  quotation := "全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举。如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。在非常情况结束后一年内，必须完成下届全国人民代表大会代表的选举。"

@[legal_source] def ordinaryElectionSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨60,0⟩,"2"⟩
  quotation := "全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举。"

def ordinaryElectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := ordinaryElectionSource
  methods := [.literal]
  status := .unverified
  conclusion := "下届代表选举须在本届届满两个月以前完成；期限含截止日，按日历月而非固定天数。"
  scopeNote := "通常情形，非第二款非常情况的延任路径。"
  assumptions := ["由届满日倒推两个月，月末截取；其他日历调整未作判断。"]
  externalFacts := ["实际届满日和选举完成日。"]

def extensionVoteReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art60p2
  methods := [.literal]
  status := .unverified
  conclusion := "非常情况导致选举不能进行、常委会全体成员三分之二以上通过时，才可推迟选举并延长届期。"
  scopeNote := "分母为全体组成人员，门槛包含恰好三分之二；不混入会议出席门槛。"
  externalFacts := ["非常情况确实阻止选举；全体成员数及实际赞成票。"]
  assumptions := ["人数为正且赞成数不超过全体；以交叉相乘精确比较。"]

def electionAfterEmergencyReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art60p2
  methods := [.literal]
  status := .unverified
  conclusion := "在非常情况结束后一年内必须完成下届代表选举。"
  scopeNote := "非常情况结束后至一年期限，非通常两个月截止日。"
  assumptions := ["不计结束当天，一年期限末日计入，月末截取；未判断节假日顺延。"]
  externalFacts := ["非常情况实际结束日及选举完成日。"]

/-- 第60条第二款通常选举。届满日和选举完成日由调用方提供。模型从届满日倒推两个日历月，遇月末截取，含截止日。 -/
@[legal_model] def ordinaryElectionTimely (expiry completed : Ymd) : Option Bool := do
  let cutoff ← expiry.subMonthsClamped? 2
  guard completed.valid
  return completed.le cutoff

/-- 赞成票以全体常委会组成人员为分母，包括未出席者。 -/
@[legal_model] def extensionVoteBound (members : Nat) : Bound :=
  ⟨.ge, 2 * members, .count, ⟨"常委会全体组成人员", "赞成票乘三与全体人数乘二比较"⟩⟩

/-- 推迟选举并延长本届任期的事实条件是非常情况确实导致选举无法进行。 -/
@[legal_model] def mayExtendTerm (actor : OrgId) (exceptionPreventsElection : Bool) (yes members : Nat) : Bool :=
  actor == npcscOrgId && exceptionPreventsElection && members > 0 && yes ≤ members &&
    (extensionVoteBound members).holds (3 * yes)

/-- 日期计算约定：不计非常情况结束当天，一年期限末日计入，遇月末按日历截取。节假日顺延与非常情况何时结束另行判断。 -/
@[legal_model] def electionAfterEmergency (ended elected : Ymd) : Option Bool := do
  let deadline ← ended.addYearsClamped? 1
  guard elected.valid
  return ended.lt elected && elected.le deadline

@[law_binding] def ordinaryElectionBinding : CnLaw.LegalModel.ValueBinding (Ymd → Ymd → Option Bool) :=
  .ofModel ⟨ordinaryElectionReading, ordinaryElectionTimely⟩

@[law_binding] def extensionVoteModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofModel ⟨extensionVoteReading, (extensionVoteBound, mayExtendTerm)⟩

@[law_binding] def electionAfterEmergencyModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofModel ⟨electionAfterEmergencyReading, electionAfterEmergency⟩

theorem mayExtendTerm_iff (actor : OrgId) (blocked : Bool) (yes members : Nat) :
    mayExtendTerm actor blocked yes members = true ↔
      actor = npcscOrgId ∧ blocked = true ∧ 0 < members ∧ yes ≤ members ∧ 2 * members ≤ 3 * yes := by
  simp [mayExtendTerm, extensionVoteBound, Bound.holds, and_assoc]
  intros; exact decide_eq_true_iff

/-! ### 模型回归 -/

example : mayExtendTerm npcscOrgId true 2 3 = true := by decide
example : mayExtendTerm npcscOrgId false 3 3 = false := by decide

/-! ## 第61条第一款：临时会议（法源见上文共同机关职权） -/

def extraordinarySessionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art61p1
  methods := [.literal]
  status := .unverified
  conclusion := "常委会认为必要或五分之一以上代表提议，任一路径均可触发临时召集。"
  scopeNote := "仅临时会议的召集依据。"
  assumptions := ["代表数为正数，提议人数不超过全体人数；用整数乘法表达五分之一以上。"]
  externalFacts := ["常委会必要性认定、实际代表人数及提议人数。"]

/-- 第61条第一、二款的两条临时召集路径。输入人数为已核定的全体代表数及提议人数。
本谓词只确认召集条件，不断言会议已经召开。 -/
@[legal_model] def extraordinaryGround (committeeDeemsNecessary : Bool) (proposers total : Nat) : Prop :=
  committeeDeemsNecessary = true ∨ (0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers)

@[law_binding] def extraordinarySessionModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofModel ⟨extraordinarySessionReading, extraordinaryGround⟩

theorem proposalGround_iff (proposers total : Nat) :
    extraordinaryGround false proposers total ↔
      0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers := by
  simp [extraordinaryGround]

/-! ### 模型回归 -/

example : extraordinaryGround false 2 10 := by rw [proposalGround_iff]; decide
example : ¬ extraordinaryGround false 1 10 := by rw [proposalGround_iff]; decide

/-! ## 第61条第二款：主席团主持本次会议（法源见上文共同机关职权） -/

def presidiumReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := source2018Art61p2
  methods := [.literal]
  status := .unverified
  conclusion := "举行会议时，由全国人大选举主席团主持该次会议。"
  scopeNote := "该次全国人大会议，不能外推到其他会议。"
  externalFacts := ["正在举行会议及主席团为本次会议而选出。"]

/-- 第61条第二款。主席团须由正在举行会议的全国人大选出，主持本次会议。 -/
@[legal_model] def presidiumMayChair (elector : OrgId) (inSession electedForSession : Bool) : Bool :=
  elector == Function.electSessionPresidium.holder && inSession && electedForSession

@[law_binding] def presidiumModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofModel ⟨presidiumReading, presidiumMayChair⟩

/-! ### 模型回归 -/

example : presidiumMayChair npcOrgId true true = true := by decide
example : presidiumMayChair npcOrgId false true = false := by decide

end CnLaw.Semantics.Constitution.Congress

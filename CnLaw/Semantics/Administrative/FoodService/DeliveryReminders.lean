import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Administrative.FixedFines.Administrative
import CnLawNational.S.Administrative.S074

/-!
# 外卖提示与餐品信息能否相互替代

《反食品浪费法》（2021 年 4 月 29 日施行）第 7 条第 1 款第 2 项、第 2 款，
第 10 条、第 28 条第 1、2 款。《餐饮业促进和经营管理办法》第 14 条第 3 款、
第 21 条自 2025 年 6 月 15 日起适用。按同一主体、同一笔服务核验。
全国体检线索 3f516dff69e7 的两种解释分别计算，结果有分歧时保留复核。
-/
namespace CnLaw.Semantics.DeliveryReminders

open CnLawNational.S.Administrative.S074

theorem sources_live :
    ([⟨s_7, "1", some 0⟩, ⟨s_7, "2", some 1⟩, ⟨s_10, "1", some 0⟩,
      ⟨s_28, "1", some 0⟩, ⟨s_28, "2", some 1⟩] : List Loc).all Loc.inForce = true := by
  decide

/-- 平台身份与本笔交易的餐饮服务经营者身份分别查明，允许同一主体兼具两者。 -/
inductive Service where
  | noCatering | viaPlatform | ownSystem | otherCatering
  deriving DecidableEq, Repr

structure Page where
  platform : Bool
  service : Service
  prominentReminder : Bool
  /-- 暂不考虑餐品信息缺项，其他提示行为是否已满足主动提醒要求。 -/
  activeReminder : Option Bool
  /-- 信息是否足以满足分量、规格或者建议消费人数等要求，由外部核实。 -/
  platformInfo : Bool
  browsingInfo : Bool
  deriving Repr

/-- 第 10 条前句，针对平台的显著提示义务。 -/
def platformBreach (p : Page) : Bool := p.platform && !p.prominentReminder

/-- 第 10 条后句，针对通过平台提供服务的经营者。 -/
def missingInfo (p : Page) : Bool :=
  decide (p.service = .viaPlatform) && !p.platformInfo

/-- 办法第 14 条第 3 款。只核适用时的浏览页标注，另核主动提示。 -/
def browsingBreach (p : Page) : Bool :=
  decide (p.service = .viaPlatform ∨ p.service = .ownSystem) && !p.browsingInfo

theorem platform_iff (p) :
    platformBreach p = true ↔ p.platform = true ∧ p.prominentReminder = false := by
  simp [platformBreach]

theorem information_iff (p) :
    missingInfo p = true ↔ p.service = .viaPlatform ∧ p.platformInfo = false := by
  simp [missingInfo]

theorem browsing_iff (p) :
    browsingBreach p = true ↔
      (p.service = .viaPlatform ∨ p.service = .ownSystem) ∧ p.browsingInfo = false := by
  simp [browsingBreach]

/-- 即使两处信息核验结果相同，办法仍单独覆盖自有外卖信息系统。 -/
theorem extra_channel_iff (p : Page) (same : p.platformInfo = p.browsingInfo) :
    browsingBreach p = true ∧ missingInfo p = false ↔
      p.service = .ownSystem ∧ p.browsingInfo = false := by
  cases hs : p.service <;> simp [browsingBreach, missingInfo, hs, same]

inductive Reading where
  | separate | includesInfo
  deriving DecidableEq

/-- 第 28 条第 1 款责令改正、警告的客观要件。
分列口径只看提醒。涵摄口径也将第 10 条后句的信息缺失计入提醒不足。 -/
def warning (r : Reading) (p : Page) : Option Bool :=
  if p.service = .noCatering then some false
  else if r = .includesInfo ∧ missingInfo p = true then some true
  else p.activeReminder.map (!·)

/-- 两种解释或证据不能确定同一结论时，保留待核。 -/
def commonWarning (p : Page) : Option Bool :=
  if warning .separate p = warning .includesInfo p then warning .separate p else none

theorem reminder_iff (p) :
    warning .separate p = some true ↔
      p.service ≠ .noCatering ∧ p.activeReminder = some false := by
  cases h : p.activeReminder <;> by_cases hs : p.service = .noCatering <;>
    simp [warning, h, hs]

theorem broader_iff (p) :
    warning .includesInfo p = some true ↔
      warning .separate p = some true ∨ missingInfo p = true := by
  by_cases hs : p.service = .noCatering
  · simp [warning, missingInfo, hs]
  · cases hi : missingInfo p <;> simp [warning, hs, hi]

theorem no_reverse (p : Page) (h : warning .separate p = some true) :
    warning .includesInfo p = some true := (broader_iff p).mpr (.inl h)

/-- 唯一能使两种口径给出相反确定结果的情形。 -/
theorem contrary_iff (p) :
    warning .separate p = some false ∧ warning .includesInfo p = some true ↔
      p.service = .viaPlatform ∧ p.platformInfo = false ∧ p.activeReminder = some true := by
  rw [broader_iff, information_iff]
  by_cases hs : p.service = .noCatering
  · simp [warning, hs]
  · cases hr : p.activeReminder <;> simp [warning, hs, hr] <;> grind

theorem unresolved_iff (p) :
    commonWarning p = none ↔ p.service ≠ .noCatering ∧
      (p.activeReminder = none ∨
        (p.activeReminder = some true ∧ missingInfo p = true)) := by
  by_cases hs : p.service = .noCatering
  · simp [commonWarning, warning, hs]
  · cases hr : p.activeReminder with
    | none => cases hi : missingInfo p <;> simp [commonWarning, warning, hs, hr, hi]
    | some b => cases b <;> cases hi : missingInfo p <;>
        simp [commonWarning, warning, hs, hr, hi]

theorem platform_alone (p : Page) (h : p.service = .noCatering) :
    commonWarning p = some false ∧ missingInfo p = false ∧ browsingBreach p = false := by
  simp [commonWarning, warning, missingInfo, browsingBreach, h]

/-- 为避免把证据不全当作否定，仅在已查明其他主动提醒的外卖商户间比较真值。 -/
def comparable (p : Page) : Prop :=
  p.service = .viaPlatform ∧ p.activeReminder ≠ none

def separateCandidate : Interpretation.Candidate Page where
  id := "food-waste.separate"
  provisionId := "cn_04_074#art28.1"
  methods := [.literal, .systematic]
  basis := {
    kind := .adminNormative
    sourceTitle := "餐饮业促进和经营管理办法第14条第3款、第21条"
    documentNumber := "商务部令2025年第3号"
    effectiveDate := some 20250615
    scopeNote := "标注与提醒并列，结合反食品浪费法第7、10、28条作分列解释，规章未明定排除警告。"
  }
  status := .unverified
  applies := comparable
  holds := fun p => warning .separate p = some true

def inclusiveCandidate : Interpretation.Candidate Page where
  id := "food-waste.includes-info"
  provisionId := "cn_04_074#art28.1"
  methods := [.systematic, .purposive]
  basis := {
    kind := .doctrinalOpinion
    sourceTitle := "反食品浪费法第7、10、28条衔接的解释假设"
    scopeNote := "参照浙江2023年通报第五案（嘉善），将缺少餐品信息纳入提醒不足。个案未明确其他提醒是否充分。"
  }
  status := .unverified
  applies := comparable
  holds := fun p => warning .includesInfo p = some true

private def shop : Page := ⟨false, .viaPlatform, false, some true, false, false⟩

/-- 同一主体和事实，两种待核口径在共同适用域内给出相反结论。 -/
theorem candidates_disagree :
    Interpretation.DisagreeOn
      (fun p => separateCandidate.applies p ∧ inclusiveCandidate.applies p)
      separateCandidate.holds inclusiveCandidate.holds := by
  have h : comparable shop := by unfold comparable; decide
  refine ⟨shop, ⟨h, h⟩, .inr ⟨?_, ?_⟩⟩
  · change warning .includesInfo shop = some true
    decide
  · change warning .separate shop ≠ some true
    decide

/-- 即便两个算式在一笔交易上结果一致，也不能由待核解释推出有权结论。 -/
theorem pending_not_conclusive (day : Nat) (p : Page) (outcome : Prop) :
    ¬ Interpretation.ConclusionAt [separateCandidate, inclusiveCandidate] day p outcome := by
  rintro ⟨⟨c, hc, he⟩, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact Bool.false_ne_true he.1

/-- 诱导或误导超量点餐的因果关系、由此造成的明显浪费与拒不改正均须另证。 -/
structure Order where
  inducedOrMisled : Bool
  excessOrder : Bool
  obviousWaste : Bool
  refusal : Bool

def prohibited (s : Service) (o : Order) : Bool :=
  decide (s ≠ .noCatering) && o.inducedOrMisled && o.excessOrder

def warningForWaste (s : Service) (o : Order) : Bool :=
  prohibited s o && o.obviousWaste

open FixedFine

/-- 复用第 28 条第 2 款既有金额内核，另查主体。 -/
def fine (s : Service) (o : Order) : Route :=
  if s = .noCatering then .outside
  else FoodWaste.route o.inducedOrMisled o.excessOrder o.obviousWaste o.refusal

theorem prohibited_iff (s o) :
    prohibited s o = true ↔
      s ≠ .noCatering ∧ o.inducedOrMisled = true ∧ o.excessOrder = true := by
  simp [prohibited, and_assoc]

theorem warning_for_waste_iff (s o) :
    warningForWaste s o = true ↔ prohibited s o = true ∧ o.obviousWaste = true := by
  simp [warningForWaste]

theorem admissible_iff (s o n) :
    accepts (fine s o) n = true ↔
      warningForWaste s o = true ∧ o.refusal = true ∧ 100000 ≤ n ∧ n ≤ 1000000 := by
  by_cases hs : s = .noCatering
  · simp [fine, hs, accepts_outside, warningForWaste, prohibited]
  · simp [fine, hs, FoodWaste.admissible_iff, warningForWaste, prohibited, and_assoc]

theorem fine_exists_iff (s o) :
    (∃ n, accepts (fine s o) n = true) ↔ warningForWaste s o = true ∧ o.refusal = true := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨((admissible_iff s o n).mp hn).1, ((admissible_iff s o n).mp hn).2.1⟩
  · rintro ⟨hw, hr⟩
    exact ⟨100000, (admissible_iff s o _).mpr ⟨hw, hr, Nat.le_refl _, by decide⟩⟩

private def excess : Order := ⟨true, true, true, true⟩

example : warning .separate shop = some false ∧ warning .includesInfo shop = some true := by decide
example : commonWarning shop = none := by decide
example : commonWarning {shop with activeReminder := none, platformInfo := true} = none := by decide
example : commonWarning {shop with activeReminder := some false} = some true := by decide
example : commonWarning {shop with platformInfo := true} = some false := by decide
example :
    let both := { shop with platform := true }
    platformBreach both = true ∧ missingInfo both = true := by decide
example :
    let platform := { shop with platform := true, service := .noCatering, activeReminder := none }
    platformBreach platform = true ∧ commonWarning platform = some false := by decide
example : missingInfo {shop with service := .ownSystem} = false ∧
    browsingBreach {shop with service := .ownSystem} = true := by decide
example : fine .noCatering excess = .outside := by decide
example : prohibited .ownSystem {excess with obviousWaste := false} = true ∧
    warningForWaste .ownSystem {excess with obviousWaste := false} = false := by decide
example : warningForWaste .viaPlatform {excess with refusal := false} = true ∧
    fine .viaPlatform {excess with refusal := false} = .outside := by decide
example : inspect (fine .viaPlatform excess) 99999 = .below := by decide
example : inspect (fine .viaPlatform excess) 100000 = .within := by decide
example : inspect (fine .viaPlatform excess) 1000000 = .within := by decide
example : inspect (fine .viaPlatform excess) 1000001 = .above := by decide

end CnLaw.Semantics.DeliveryReminders

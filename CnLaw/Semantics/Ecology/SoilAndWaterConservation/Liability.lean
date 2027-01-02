import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《水土保持法》第48、49、52–57条：法律责任幅度、计量罚则与跨条程序差异

《中华人民共和国水土保持法》（2010-12-25 修订通过，2011-03-01 施行，全国骨架 `cn_07_009`，
镜像锚点 `lexifina/china-law@8cfb75cfc5`）第六章法律责任（不含已在
`CnLaw/Findings/NationalAudit/Ecological.lean` 登记的第 51 条）：

- 第 48 条：崩塌、滑坡危险区或泥石流易发区取土、挖砂、采石等，个人 1,000–10,000 元，单位 20,000–200,000 元；
- 第 49 条：禁止开垦陡坡地或植物保护带开垦开发，按面积对个人 ≤ 2 元/平方米、对单位 ≤ 10 元/平方米；
- 第 52 条：林区采伐不依法防流失，责令限期改正；造成水土流失的，按流失面积 2–10 元/平方米；
- 第 53 条：三项方案报批违法情形，先责令限期补办，**逾期不补办**方处 50,000–500,000 元罚款；
- 第 54 条：水土保持设施未经验收或验收不合格投产使用，**无逾期前置**，直接责令停产并处 50,000–500,000 元罚款；
- 第 55 条：专门存放地外倾倒弃渣，按倾倒数量 10–20 元/立方米；逾期不清理可代为清理；
- 第 56 条：造成水土流失不进行治理，责令限期治理；逾期不治理可代为治理；
- 第 57 条：拒缴水土保持补偿费，逾期不缴自滞纳之日起按日加收滞纳部分万分之五滞纳金，可处应缴费 3 倍以下罚款。

全部金额以精确整数“分”（1 元 = 100 分）计，面积以非负整数平方米（`Sqm`）计，体积以非负整数立方米（`Cum`）计，
逾期天数以非负整数日（`Days`）计，零浮点。缺失计量参数统一传 `none` 并返回 `.undetermined`，绝不补零。
第 57 条仅刻画条文字面日万分之五滞纳金公式；其超过 2,000 日后超出本金并与《行政强制法》第 45 条第 2 款衔接的
问题仅作显性定理提示与待法学复核，不在本条函数内擅自添加原文未写的封顶。
-/

namespace CnLaw.Semantics.Ecology.SoilAndWaterConservation.Liability

open CnLaw CnLaw.Organization CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 一、公共主体类型与精确整数辅助谓词 -/

/-- 第 48、49 条区分的违法主体类别。 -/
@[legal_model, legal_non_action] inductive OffenderKind where
  | individual
  | unit
  deriving DecidableEq, Repr

@[legal_model] def offenderKinds : LegalModel (List OffenderKind) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 48 "1"
       "违反本法规定，在崩塌、滑坡危险区或者泥石流易发区从事取土、挖砂、采石等可能造成水土流失的活动的，由县级以上地方人民政府水行政主管部门责令停止违法行为，没收违法所得，对个人处一千元以上一万元以下的罚款，对单位处二万元以上二十万元以下的罚款。"
     methods := [.literal]
     conclusion := "第 48、49 条区分个人与单位两类违法主体。"
     scopeNote := "仅登记主体枚举项，具体罚款幅度见各条模型。" },
   [.individual, .unit]⟩

@[legal_model] def offenderKindMapping : LegalModel.EnumerationMapping offenderKinds :=
  { entries := [("对个人", [.individual]), ("对单位", [.unit])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_auxiliary "闭区间精确整数判断，缺测返回 undetermined"]
private def inBandOption (lo hi : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => .ofBool (decide (lo ≤ n ∧ n ≤ hi))

@[legal_auxiliary "闭区间辅助谓词纯算术肯定等价引理"]
private theorem inBandOption_established_iff (lo hi : Nat) (x : Option Nat) :
    inBandOption lo hi x = .established ↔ ∃ p, x = some p ∧ lo ≤ p ∧ p ≤ hi := by
  cases x with
  | none => simp [inBandOption]
  | some p => simp [inBandOption, FactStatus.ofBool_eq_established_iff]

@[legal_auxiliary "闭区间辅助谓词纯算术否定等价引理"]
private theorem inBandOption_negated_iff (lo hi : Nat) (x : Option Nat) :
    inBandOption lo hi x = .negated ↔ ∃ p, x = some p ∧ (p < lo ∨ hi < p) := by
  cases x with
  | none => simp [inBandOption]
  | some p =>
    simp only [inBandOption, FactStatus.ofBool_eq_negated_iff, Option.some.injEq, exists_eq_left']
    by_cases hlo : lo ≤ p <;> by_cases hhi : p ≤ hi <;> simp [hlo, hhi] <;> omega

@[legal_auxiliary "两项均须给出方能核验之闭区间判断，任一缺测返回 undetermined"]
private def inScaledBandOption (loRate hiRate : Nat) (qtyFen : Option Nat) (proposedFen : Option Nat) :
    FactStatus :=
  match qtyFen, proposedFen with
  | some q, some p => .ofBool (decide (loRate * q ≤ p ∧ p ≤ hiRate * q))
  | _, _ => .undetermined

@[legal_auxiliary "比例闭区间辅助谓词纯算术肯定等价引理"]
private theorem inScaledBandOption_established_iff (loRate hiRate : Nat) (qty proposed : Option Nat) :
    inScaledBandOption loRate hiRate qty proposed = .established ↔
      ∃ q p, qty = some q ∧ proposed = some p ∧ loRate * q ≤ p ∧ p ≤ hiRate * q := by
  cases qty <;> cases proposed <;>
    simp [inScaledBandOption, FactStatus.ofBool_eq_established_iff]

@[legal_auxiliary "比例闭区间辅助谓词纯算术否定等价引理"]
private theorem inScaledBandOption_negated_iff (loRate hiRate : Nat) (qty proposed : Option Nat) :
    inScaledBandOption loRate hiRate qty proposed = .negated ↔
      ∃ q p, qty = some q ∧ proposed = some p ∧ (p < loRate * q ∨ hiRate * q < p) := by
  cases qty <;> cases proposed <;>
    simp only [inScaledBandOption, FactStatus.ofBool_eq_negated_iff, Option.some.injEq,
      exists_eq_left', reduceCtorEq, false_and, exists_false, exists_const]
  rename_i q p
  by_cases hlo : loRate * q ≤ p <;> by_cases hhi : p ≤ hiRate * q <;> simp [hlo, hhi] <;> omega

@[legal_auxiliary "两项均须给出方能核验之上界判断，任一缺测返回 undetermined"]
private def leScaledOption (hiRate : Nat) (qty : Option Nat) (proposedFen : Option Nat) :
    FactStatus :=
  match qty, proposedFen with
  | some q, some p => .ofBool (decide (p ≤ hiRate * q))
  | _, _ => .undetermined

@[legal_auxiliary "比例上界辅助谓词纯算术肯定等价引理"]
private theorem leScaledOption_established_iff (hiRate : Nat) (qty proposed : Option Nat) :
    leScaledOption hiRate qty proposed = .established ↔
      ∃ q p, qty = some q ∧ proposed = some p ∧ p ≤ hiRate * q := by
  cases qty <;> cases proposed <;>
    simp [leScaledOption, FactStatus.ofBool_eq_established_iff]

@[legal_auxiliary "比例上界辅助谓词纯算术否定等价引理"]
private theorem leScaledOption_negated_iff (hiRate : Nat) (qty proposed : Option Nat) :
    leScaledOption hiRate qty proposed = .negated ↔
      ∃ q p, qty = some q ∧ proposed = some p ∧ hiRate * q < p := by
  cases qty <;> cases proposed <;>
    simp only [leScaledOption, FactStatus.ofBool_eq_negated_iff, Option.some.injEq,
      exists_eq_left', reduceCtorEq, false_and, exists_false, exists_const]
  rename_i q p
  by_cases hle : p ≤ hiRate * q <;> simp [hle] <;> omega

@[legal_auxiliary "第 57 条字面日万分之五滞纳金精确交叉相乘判断，缺测返回 undetermined"]
private def lateFeeWithinLiteral (unpaidFen overdueDays proposedLateFeeFen : Option Nat) :
    FactStatus :=
  match unpaidFen, overdueDays, proposedLateFeeFen with
  | some u, some d, some p => .ofBool (decide (10_000 * p ≤ 5 * u * d))
  | _, _, _ => .undetermined

/-! ## 二、第 48 条：崩塌、滑坡危险区或泥石流易发区取土挖砂采石罚款 -/

@[legal_auxiliary "第 48 条按主体类别给出的罚款区间（分，含端点）：个人 1,000–10,000 元，单位 20,000–200,000 元"]
def art48BandFen : OffenderKind → Nat × Nat
  | .individual => (100_000, 1_000_000)
  | .unit => (2_000_000, 20_000_000)

@[legal_model] def art48FineAdmissible :
    LegalModel (FactStatus → OffenderKind → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 48 "1"
       "违反本法规定，在崩塌、滑坡危险区或者泥石流易发区从事取土、挖砂、采石等可能造成水土流失的活动的，由县级以上地方人民政府水行政主管部门责令停止违法行为，没收违法所得，对个人处一千元以上一万元以下的罚款，对单位处二万元以上二十万元以下的罚款。"
     methods := [.literal]
     conclusion := "个人罚款区间为 100,000–1,000,000 分（1,000–10,000 元），单位罚款区间为 2,000,000–20,000,000 分（20,000–200,000 元），均含本数。"
     scopeNote := "仅核查拟处货币罚款是否落在法定区间；责令停止与没收违法所得不纳入本函数结论。"
     externalFacts := ["是否构成危险区/易发区禁止活动；违法主体类别；拟处罚款金额（分）。"] },
   fun violation kind proposedFen =>
     let band := art48BandFen kind
     violation.and (inBandOption band.1 band.2 proposedFen)⟩

theorem art48FineAdmissible_iff (violation : FactStatus) (kind : OffenderKind)
    (proposedFen : Option Nat) :
    (art48FineAdmissible.expected violation kind proposedFen = .established ↔
      violation = .established ∧
      ∃ p, proposedFen = some p ∧ (art48BandFen kind).1 ≤ p ∧ p ≤ (art48BandFen kind).2) ∧
    (art48FineAdmissible.expected violation kind proposedFen = .negated ↔
      violation = .negated ∨
      ∃ p, proposedFen = some p ∧ (p < (art48BandFen kind).1 ∨ (art48BandFen kind).2 < p)) := by
  simp only [art48FineAdmissible, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, inBandOption_established_iff, inBandOption_negated_iff,
    and_self]

theorem art48_unit_is_twenty_times_individual :
    (art48BandFen .unit).1 = 20 * (art48BandFen .individual).1 ∧
    (art48BandFen .unit).2 = 20 * (art48BandFen .individual).2 := by
  decide

theorem art48_tight_boundaries :
    art48FineAdmissible.expected .established .individual (some 99_999) = .negated ∧
    art48FineAdmissible.expected .established .individual (some 100_000) = .established ∧
    art48FineAdmissible.expected .established .individual (some 1_000_000) = .established ∧
    art48FineAdmissible.expected .established .individual (some 1_000_001) = .negated ∧
    art48FineAdmissible.expected .established .unit (some 1_999_999) = .negated ∧
    art48FineAdmissible.expected .established .unit (some 2_000_000) = .established ∧
    art48FineAdmissible.expected .established .unit (some 20_000_000) = .established ∧
    art48FineAdmissible.expected .established .unit (some 20_000_001) = .negated ∧
    art48FineAdmissible.expected .established .individual none = .undetermined := by
  decide

/-! ## 三、第 49 条：陡坡地或植物保护带违规开垦按面积罚款 -/

@[legal_auxiliary "第 49 条每平方米罚款上限（分/平方米）：个人 200 分，单位 1,000 分"]
def art49RateFenPerSqm : OffenderKind → Nat
  | .individual => 200
  | .unit => 1_000

@[legal_model] def art49FineAdmissible :
    LegalModel (FactStatus → OffenderKind → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 49 "1"
       "违反本法规定，在禁止开垦坡度以上陡坡地开垦种植农作物，或者在禁止开垦、开发的植物保护带内开垦、开发的，由县级以上地方人民政府水行政主管部门责令停止违法行为，采取退耕、恢复植被等补救措施；按照开垦或者开发面积，可以对个人处每平方米二元以下的罚款、对单位处每平方米十元以下的罚款。"
     methods := [.literal]
     conclusion := "按开垦或开发面积（平方米）计，个人罚款上限为 200 分/平方米（2 元/平方米），单位上限为 1,000 分/平方米（10 元/平方米），含本数。"
     scopeNote := "仅核查拟处货币罚款是否不超按面积计算的法定上限；条文用语为“可以”处罚，不评判个案裁量是否处以罚款。"
     externalFacts := ["是否违规开垦或开发；主体类别；开垦或开发面积（平方米）；拟处罚款（分）。"] },
   fun violation kind areaSqm proposedFen =>
     violation.and (leScaledOption (art49RateFenPerSqm kind) areaSqm proposedFen)⟩

theorem art49FineAdmissible_iff (violation : FactStatus) (kind : OffenderKind)
    (areaSqm proposedFen : Option Nat) :
    (art49FineAdmissible.expected violation kind areaSqm proposedFen = .established ↔
      violation = .established ∧
      ∃ a p, areaSqm = some a ∧ proposedFen = some p ∧ p ≤ art49RateFenPerSqm kind * a) ∧
    (art49FineAdmissible.expected violation kind areaSqm proposedFen = .negated ↔
      violation = .negated ∨
      ∃ a p, areaSqm = some a ∧ proposedFen = some p ∧ art49RateFenPerSqm kind * a < p) := by
  simp only [art49FineAdmissible, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, leScaledOption_established_iff, leScaledOption_negated_iff,
    and_self]

theorem art49_tight_boundaries :
    art49FineAdmissible.expected .established .individual (some 10) (some 2_000) = .established ∧
    art49FineAdmissible.expected .established .individual (some 10) (some 2_001) = .negated ∧
    art49FineAdmissible.expected .established .unit (some 10) (some 10_000) = .established ∧
    art49FineAdmissible.expected .established .unit (some 10) (some 10_001) = .negated ∧
    art49FineAdmissible.expected .established .unit none (some 10_000) = .undetermined := by
  decide

/-! ## 四、第 52 条：林区采伐不依法防流失的改正义务与按流失面积罚款 -/

/-- 返回 `(应当责令限期改正并采取补救措施, 拟处罚款符合法定区间)`。 -/
@[legal_model] def art52Sanction :
    LegalModel (FactStatus → FactStatus → Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 52 "1"
       "在林区采伐林木不依法采取防止水土流失措施的，由县级以上地方人民政府林业主管部门、水行政主管部门责令限期改正，采取补救措施；造成水土流失的，由水行政主管部门按照造成水土流失的面积处每平方米二元以上十元以下的罚款。"
     methods := [.literal]
     conclusion := "林区采伐未依法采取防流失措施即触发限期改正与补救；另行造成水土流失的，按流失面积处 200–1,000 分/平方米（2–10 元/平方米）罚款。"
     scopeNote := "不评判采伐林木许可效力与林业/水行政两部门执法分工。"
     externalFacts := ["是否林区采伐未依法防流失；是否造成水土流失；流失面积（平方米）；拟处罚款（分）。"] },
   fun violation causedLoss lossAreaSqm proposedFen =>
     (violation,
      (violation.and causedLoss).and (inScaledBandOption 200 1_000 lossAreaSqm proposedFen))⟩

theorem art52Sanction_order_iff (violation causedLoss : FactStatus)
    (lossAreaSqm proposedFen : Option Nat) :
    ((art52Sanction.expected violation causedLoss lossAreaSqm proposedFen).1 = .established ↔
      violation = .established) ∧
    ((art52Sanction.expected violation causedLoss lossAreaSqm proposedFen).1 = .negated ↔
      violation = .negated) := by
  simp [art52Sanction]

theorem art52Sanction_fine_iff (violation causedLoss : FactStatus)
    (lossAreaSqm proposedFen : Option Nat) :
    ((art52Sanction.expected violation causedLoss lossAreaSqm proposedFen).2 = .established ↔
      violation = .established ∧ causedLoss = .established ∧
      ∃ a p, lossAreaSqm = some a ∧ proposedFen = some p ∧ 200 * a ≤ p ∧ p ≤ 1_000 * a) ∧
    ((art52Sanction.expected violation causedLoss lossAreaSqm proposedFen).2 = .negated ↔
      violation = .negated ∨ causedLoss = .negated ∨
      ∃ a p, lossAreaSqm = some a ∧ proposedFen = some p ∧ (p < 200 * a ∨ 1_000 * a < p)) := by
  simp only [art52Sanction, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, inScaledBandOption_established_iff,
    inScaledBandOption_negated_iff, and_assoc, or_assoc, and_self]

theorem art52_witnesses :
    art52Sanction.expected .established .negated (some 10) (some 5_000) =
      (.established, .negated) ∧
    art52Sanction.expected .established .established (some 10) (some 1_999) =
      (.established, .negated) ∧
    art52Sanction.expected .established .established (some 10) (some 2_000) =
      (.established, .established) ∧
    art52Sanction.expected .established .established (some 10) (some 10_000) =
      (.established, .established) ∧
    art52Sanction.expected .established .established (some 10) (some 10_001) =
      (.established, .negated) ∧
    art52Sanction.expected .established .established none (some 5_000) =
      (.established, .undetermined) := by
  decide

/-! ## 五、第 53 条与第 54 条：报批违法（须逾期）与未验收投产（直接并罚）之跨条非对称性 -/

@[legal_model] structure Art53Facts where
  /-- （一）应当编制水土保持方案但未编制或未经批准而开工建设。 -/
  noApprovedSchemeStart : FactStatus
  /-- （二）地点、规模重大变化，未补充修改方案或未经原审批机关批准。 -/
  majorChangeUnapproved : FactStatus
  /-- （三）实施过程中未经原审批机关批准对水土保持措施作出重大变更。 -/
  measuresChangeUnapproved : FactStatus
  /-- 经责令限期补办手续后逾期仍不补办。 -/
  overdueWithoutRectification : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(责令停止违法行为并限期补办手续, 逾期不补办罚款符合法定区间)`。 -/
@[legal_model] def art53Sanction :
    LegalModel (Art53Facts → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 53 "1"
       "违反本法规定，有下列行为之一的，由县级以上人民政府水行政主管部门责令停止违法行为，限期补办手续；逾期不补办手续的，处五万元以上五十万元以下的罚款；对生产建设单位直接负责的主管人员和其他直接责任人员依法给予处分："
     supporting := [
       ⟨.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 53 "1.1"
         "（一）依法应当编制水土保持方案的生产建设项目，未编制水土保持方案或者编制的水土保持方案未经批准而开工建设的；",
         .relatedProvision, "第 53 条第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 53 "1.2"
         "（二）生产建设项目的地点、规模发生重大变化，未补充、修改水土保持方案或者补充、修改的水土保持方案未经原审批机关批准的；",
         .relatedProvision, "第 53 条第（二）项。"⟩,
       ⟨.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 53 "1.3"
         "（三）水土保持方案实施过程中，未经原审批机关批准，对水土保持措施作出重大变更的。",
         .relatedProvision, "第 53 条第（三）项。"⟩]
     methods := [.literal]
     conclusion := "命中三项之一即触发责令停止与限期补办；逾期不补办时，罚款区间为 5,000,000–50,000,000 分（50,000–500,000 元），含本数。"
     scopeNote := "仅核查责令补办与罚款区间；责任人员依法处分由外部人事/监察规则认定。"
     externalFacts := ["三项违法行为是否成立；是否逾期不补办手续；拟处罚款（分）。"] },
   fun f proposedFen =>
     let trigger := f.noApprovedSchemeStart.or (f.majorChangeUnapproved.or f.measuresChangeUnapproved)
     (trigger,
      (trigger.and f.overdueWithoutRectification).and
        (inBandOption 5_000_000 50_000_000 proposedFen))⟩

theorem art53Sanction_order_iff (f : Art53Facts) (proposedFen : Option Nat) :
    ((art53Sanction.expected f proposedFen).1 = .established ↔
      f.noApprovedSchemeStart = .established ∨
      f.majorChangeUnapproved = .established ∨
      f.measuresChangeUnapproved = .established) ∧
    ((art53Sanction.expected f proposedFen).1 = .negated ↔
      f.noApprovedSchemeStart = .negated ∧
      f.majorChangeUnapproved = .negated ∧
      f.measuresChangeUnapproved = .negated) := by
  simp [art53Sanction, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art53Sanction_fine_iff (f : Art53Facts) (proposedFen : Option Nat) :
    ((art53Sanction.expected f proposedFen).2 = .established ↔
      (f.noApprovedSchemeStart = .established ∨
       f.majorChangeUnapproved = .established ∨
       f.measuresChangeUnapproved = .established) ∧
      f.overdueWithoutRectification = .established ∧
      ∃ p, proposedFen = some p ∧ 5_000_000 ≤ p ∧ p ≤ 50_000_000) ∧
    ((art53Sanction.expected f proposedFen).2 = .negated ↔
      (f.noApprovedSchemeStart = .negated ∧
       f.majorChangeUnapproved = .negated ∧
       f.measuresChangeUnapproved = .negated) ∨
      f.overdueWithoutRectification = .negated ∨
      ∃ p, proposedFen = some p ∧ (p < 5_000_000 ∨ 50_000_000 < p)) := by
  simp only [art53Sanction, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, inBandOption_established_iff, inBandOption_negated_iff,
    and_assoc, or_assoc, and_self]

/-- 返回 `(责令停止生产或者使用直至验收合格, 并处罚款符合法定区间)`。 -/
@[legal_model] def art54Sanction :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 54 "1"
       "违反本法规定，水土保持设施未经验收或者验收不合格将生产建设项目投产使用的，由县级以上人民政府水行政主管部门责令停止生产或者使用，直至验收合格，并处五万元以上五十万元以下的罚款。"
     methods := [.literal]
     conclusion := "水土保持设施未经验收或验收不合格即投产使用的，无逾期前置，直接责令停产使用并处 5,000,000–50,000,000 分（50,000–500,000 元）罚款。"
     scopeNote := "仅核查责令停产使用与罚款区间。"
     externalFacts := ["水土保持设施是否未经验收或验收不合格而投产使用；拟处罚款（分）。"] },
   fun unaccepted failedAcceptance proposedFen =>
     let trigger := unaccepted.or failedAcceptance
     (trigger, trigger.and (inBandOption 5_000_000 50_000_000 proposedFen))⟩

theorem art54Sanction_order_iff (unaccepted failedAcceptance : FactStatus)
    (proposedFen : Option Nat) :
    ((art54Sanction.expected unaccepted failedAcceptance proposedFen).1 = .established ↔
      unaccepted = .established ∨ failedAcceptance = .established) ∧
    ((art54Sanction.expected unaccepted failedAcceptance proposedFen).1 = .negated ↔
      unaccepted = .negated ∧ failedAcceptance = .negated) := by
  simp [art54Sanction, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art54Sanction_fine_iff (unaccepted failedAcceptance : FactStatus)
    (proposedFen : Option Nat) :
    ((art54Sanction.expected unaccepted failedAcceptance proposedFen).2 = .established ↔
      (unaccepted = .established ∨ failedAcceptance = .established) ∧
      ∃ p, proposedFen = some p ∧ 5_000_000 ≤ p ∧ p ≤ 50_000_000) ∧
    ((art54Sanction.expected unaccepted failedAcceptance proposedFen).2 = .negated ↔
      (unaccepted = .negated ∧ failedAcceptance = .negated) ∨
      ∃ p, proposedFen = some p ∧ (p < 5_000_000 ∨ 50_000_000 < p)) := by
  simp only [art54Sanction, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, inBandOption_established_iff, inBandOption_negated_iff,
    and_self]

/-- 跨条程序非对称性见证：罚款同为 50,000–500,000 元，第 53 条在未逾期时不得罚款，
第 54 条无“逾期不补办”前置即可直接并处 50,000–500,000 元罚款。 -/
theorem art53_vs_art54_overdue_asymmetry :
    art53Sanction.expected ⟨.established, .negated, .negated, .negated⟩ (some 5_000_000) =
      (.established, .negated) ∧
    art53Sanction.expected ⟨.established, .negated, .negated, .established⟩ (some 4_999_999) =
      (.established, .negated) ∧
    art53Sanction.expected ⟨.established, .negated, .negated, .established⟩ (some 5_000_000) =
      (.established, .established) ∧
    art53Sanction.expected ⟨.established, .negated, .negated, .established⟩ (some 50_000_001) =
      (.established, .negated) ∧
    art54Sanction.expected .established .negated (some 5_000_000) =
      (.established, .established) := by
  decide

/-! ## 六、第 55 条：专门存放地外倾倒弃渣按立方米罚款与代为清理 -/

/-- 返回 `(拟处罚款符合法定区间, 可指定有清理能力的单位代为清理)`。 -/
@[legal_model] def art55Sanction :
    LegalModel (FactStatus → FactStatus → Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 55 "1"
       "违反本法规定，在水土保持方案确定的专门存放地以外的区域倾倒砂、石、土、矸石、尾矿、废渣等的，由县级以上地方人民政府水行政主管部门责令停止违法行为，限期清理，按照倾倒数量处每立方米十元以上二十元以下的罚款；逾期仍不清理的，县级以上地方人民政府水行政主管部门可以指定有清理能力的单位代为清理，所需费用由违法行为人承担。"
     methods := [.literal]
     conclusion := "在专门存放地外倾倒弃渣按倾倒体积处 1,000–2,000 分/立方米（10–20 元/立方米）罚款；逾期仍不清理方可指定代为清理。"
     scopeNote := "仅核查罚款区间与代为清理触发条件；责令停止、限期清理及代清理费用核算另由外部核定。"
     externalFacts := ["是否违规倾倒；是否逾期仍不清理；倾倒数量（立方米）；拟处罚款（分）。"] },
   fun dumpedOutside overdueCleanup volumeCum proposedFen =>
     (dumpedOutside.and (inScaledBandOption 1_000 2_000 volumeCum proposedFen),
      dumpedOutside.and overdueCleanup)⟩

theorem art55Sanction_fine_iff (dumpedOutside overdueCleanup : FactStatus)
    (volumeCum proposedFen : Option Nat) :
    ((art55Sanction.expected dumpedOutside overdueCleanup volumeCum proposedFen).1 = .established ↔
      dumpedOutside = .established ∧
      ∃ v p, volumeCum = some v ∧ proposedFen = some p ∧ 1_000 * v ≤ p ∧ p ≤ 2_000 * v) ∧
    ((art55Sanction.expected dumpedOutside overdueCleanup volumeCum proposedFen).1 = .negated ↔
      dumpedOutside = .negated ∨
      ∃ v p, volumeCum = some v ∧ proposedFen = some p ∧ (p < 1_000 * v ∨ 2_000 * v < p)) := by
  simp only [art55Sanction, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, inScaledBandOption_established_iff,
    inScaledBandOption_negated_iff, and_self]

theorem art55Sanction_substitute_iff (dumpedOutside overdueCleanup : FactStatus)
    (volumeCum proposedFen : Option Nat) :
    ((art55Sanction.expected dumpedOutside overdueCleanup volumeCum proposedFen).2 = .established ↔
      dumpedOutside = .established ∧ overdueCleanup = .established) ∧
    ((art55Sanction.expected dumpedOutside overdueCleanup volumeCum proposedFen).2 = .negated ↔
      dumpedOutside = .negated ∨ overdueCleanup = .negated) := by
  simp [art55Sanction, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art55_witnesses :
    art55Sanction.expected .established .negated (some 10) (some 15_000) =
      (.established, .negated) ∧
    art55Sanction.expected .established .established (some 10) (some 9_999) =
      (.negated, .established) ∧
    art55Sanction.expected .established .established (some 10) (some 10_000) =
      (.established, .established) ∧
    art55Sanction.expected .established .established (some 10) (some 20_000) =
      (.established, .established) ∧
    art55Sanction.expected .established .established (some 10) (some 20_001) =
      (.negated, .established) ∧
    art55Sanction.expected .established .established none (some 15_000) =
      (.undetermined, .established) := by
  decide

/-! ## 七、第 56 条：造成水土流失不进行治理的责令限期治理与代为治理 -/

/-- 返回 `(责令限期治理, 可指定有治理能力的单位代为治理)`。 -/
@[legal_model] def art56Sanction :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 56 "1"
       "违反本法规定，开办生产建设项目或者从事其他生产建设活动造成水土流失，不进行治理的，由县级以上人民政府水行政主管部门责令限期治理；逾期仍不治理的，县级以上人民政府水行政主管部门可以指定有治理能力的单位代为治理，所需费用由违法行为人承担。"
     methods := [.literal]
     conclusion := "造成水土流失不进行治理即触发责令限期治理；逾期仍不治理方可指定有治理能力的单位代为治理。"
     scopeNote := "仅核查两项措施触发条件；代为治理费用承担数额不纳入本函数结论。"
     externalFacts := ["是否造成水土流失而不进行治理；是否逾期仍不治理。"] },
   fun causedLossNoGov overdueNoGov =>
     (causedLossNoGov, causedLossNoGov.and overdueNoGov)⟩

theorem art56Sanction_order_iff (causedLossNoGov overdueNoGov : FactStatus) :
    ((art56Sanction.expected causedLossNoGov overdueNoGov).1 = .established ↔
      causedLossNoGov = .established) ∧
    ((art56Sanction.expected causedLossNoGov overdueNoGov).1 = .negated ↔
      causedLossNoGov = .negated) := by
  simp [art56Sanction]

theorem art56Sanction_substitute_iff (causedLossNoGov overdueNoGov : FactStatus) :
    ((art56Sanction.expected causedLossNoGov overdueNoGov).2 = .established ↔
      causedLossNoGov = .established ∧ overdueNoGov = .established) ∧
    ((art56Sanction.expected causedLossNoGov overdueNoGov).2 = .negated ↔
      causedLossNoGov = .negated ∨ overdueNoGov = .negated) := by
  simp [art56Sanction, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art56_witnesses :
    art56Sanction.expected .established .negated = (.established, .negated) ∧
    art56Sanction.expected .established .undetermined = (.established, .undetermined) := by
  decide

/-! ## 八、第 57 条：拒缴水土保持补偿费之滞纳金与三倍以下罚款 -/

/-- 返回 `(责令限期缴纳, 滞纳金符合第57条字面每日万分之五公式, 罚款不超过应缴费三倍)`。 -/
@[legal_model] def art57Sanction :
    LegalModel (FactStatus → FactStatus → Option Nat → Option Nat → Option Nat →
      Option Nat → Option Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 57 "1"
       "违反本法规定，拒不缴纳水土保持补偿费的，由县级以上人民政府水行政主管部门责令限期缴纳；逾期不缴纳的，自滞纳之日起按日加收滞纳部分万分之五的滞纳金，可以处应缴水土保持补偿费三倍以下的罚款。"
     methods := [.literal]
     conclusion := "拒不缴纳即责令限期缴纳；逾期不缴时，滞纳金按字面交叉相乘 10,000 × 滞纳金 ≤ 5 × 滞纳部分 × 滞纳日数校验，罚款上限为应缴费 3 倍。"
     scopeNote := "忠实反映第 57 条字面公式，不在本条内擅自加入条文未写的本金封顶；与《行政强制法》第 45 条第 2 款的衔接见阈值定理并待法学复核。"
     externalFacts := ["是否拒不缴纳；是否逾期不缴；滞纳部分（分）；滞纳日数；应缴费（分）；拟收滞纳金（分）；拟处罚款（分）。"] },
   fun refusesPay overdue unpaidFen overdueDays dueFeeFen proposedLateFeeFen proposedFineFen =>
     let lateTriggered := refusesPay.and overdue
     (refusesPay,
      lateTriggered.and (lateFeeWithinLiteral unpaidFen overdueDays proposedLateFeeFen),
      lateTriggered.and (leScaledOption 3 dueFeeFen proposedFineFen))⟩

theorem art57Sanction_order_iff
    (refusesPay overdue : FactStatus)
    (unpaidFen overdueDays dueFeeFen proposedLateFeeFen proposedFineFen : Option Nat) :
    ((art57Sanction.expected refusesPay overdue unpaidFen overdueDays dueFeeFen
        proposedLateFeeFen proposedFineFen).1 = .established ↔ refusesPay = .established) ∧
    ((art57Sanction.expected refusesPay overdue unpaidFen overdueDays dueFeeFen
        proposedLateFeeFen proposedFineFen).1 = .negated ↔ refusesPay = .negated) := by
  simp [art57Sanction]

theorem art57Sanction_lateFee_iff
    (refusesPay overdue : FactStatus)
    (unpaidFen overdueDays dueFeeFen proposedLateFeeFen proposedFineFen : Option Nat) :
    ((art57Sanction.expected refusesPay overdue unpaidFen overdueDays dueFeeFen
        proposedLateFeeFen proposedFineFen).2.1 = .established ↔
      refusesPay = .established ∧ overdue = .established ∧
      ∃ u d p, unpaidFen = some u ∧ overdueDays = some d ∧ proposedLateFeeFen = some p ∧
        10_000 * p ≤ 5 * u * d) ∧
    ((art57Sanction.expected refusesPay overdue unpaidFen overdueDays dueFeeFen
        proposedLateFeeFen proposedFineFen).2.1 = .negated ↔
      refusesPay = .negated ∨ overdue = .negated ∨
      ∃ u d p, unpaidFen = some u ∧ overdueDays = some d ∧ proposedLateFeeFen = some p ∧
        5 * u * d < 10_000 * p) := by
  cases unpaidFen <;> cases overdueDays <;> cases proposedLateFeeFen <;>
    simp [art57Sanction, lateFeeWithinLiteral,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_established_iff, FactStatus.ofBool_eq_negated_iff,
      and_assoc, or_assoc]

theorem art57Sanction_fine_iff
    (refusesPay overdue : FactStatus)
    (unpaidFen overdueDays dueFeeFen proposedLateFeeFen proposedFineFen : Option Nat) :
    ((art57Sanction.expected refusesPay overdue unpaidFen overdueDays dueFeeFen
        proposedLateFeeFen proposedFineFen).2.2 = .established ↔
      refusesPay = .established ∧ overdue = .established ∧
      ∃ f p, dueFeeFen = some f ∧ proposedFineFen = some p ∧ p ≤ 3 * f) ∧
    ((art57Sanction.expected refusesPay overdue unpaidFen overdueDays dueFeeFen
        proposedLateFeeFen proposedFineFen).2.2 = .negated ↔
      refusesPay = .negated ∨ overdue = .negated ∨
      ∃ f p, dueFeeFen = some f ∧ proposedFineFen = some p ∧ 3 * f < p) := by
  cases dueFeeFen <;> cases proposedFineFen <;>
    simp [art57Sanction, leScaledOption,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      FactStatus.ofBool_eq_established_iff, FactStatus.ofBool_eq_negated_iff,
      and_assoc, or_assoc]

theorem art57_witnesses :
    art57Sanction.expected .established .negated
      (some 100_000) (some 10) (some 100_000) (some 500) (some 300_000) =
      (.established, .negated, .negated) ∧
    art57Sanction.expected .established .established
      (some 100_000) (some 10) (some 100_000) (some 500) (some 300_001) =
      (.established, .established, .negated) ∧
    art57Sanction.expected .established .established
      (some 100_000) (some 10) (some 100_000) (some 501) (some 300_000) =
      (.established, .negated, .established) ∧
    art57Sanction.expected .established .established
      (some 100_000) none (some 100_000) (some 500) (some 300_000) =
      (.established, .undetermined, .established) := by
  decide

/-- 跨法提示定理（待法学复核）：直接绑定 `art57Sanction.expected`——对任意正滞纳本金 `unpaidFen > 0`，
当拟收滞纳金等于本金 `unpaidFen` 时，第 57 条字面日万分之五滞纳金校验恰在 `overdueDays ≥ 2,000` 日时成立
（即 `2,000` 日恰好达到本金，超过 `2,000` 日时字面滞纳金超出本金）；与《行政强制法》（`cn_04_057`，2012-01-01 施行，
晚于 2011-03-01 施行的《水土保持法》）第 45 条第 2 款“加处罚款或者滞纳金的数额不得超出金钱给付义务的数额”
的衔接需法学复核（本定理不预设其构成立法缺陷）。 -/
theorem art57_literal_late_fee_exceeds_principal_iff (unpaidFen overdueDays : Nat)
    (hPos : 0 < unpaidFen) :
    (art57Sanction.expected .established .established
      (some unpaidFen) (some overdueDays) none (some unpaidFen) none).2.1 = .established ↔
    2_000 ≤ overdueDays := by
  have hiff := (art57Sanction_lateFee_iff .established .established
    (some unpaidFen) (some overdueDays) none (some unpaidFen) none).1
  rw [hiff]
  simp only [true_and, Option.some.injEq]
  have h1 : 10_000 * unpaidFen = unpaidFen * 10_000 := Nat.mul_comm _ _
  have h2 : 5 * unpaidFen * overdueDays = unpaidFen * (5 * overdueDays) := by
    rw [Nat.mul_comm 5 unpaidFen, Nat.mul_assoc]
  constructor
  · rintro ⟨_, _, _, rfl, rfl, rfl, h⟩
    rw [h1, h2, Nat.mul_le_mul_left_iff hPos] at h
    omega
  · intro h
    refine ⟨unpaidFen, overdueDays, unpaidFen, rfl, rfl, rfl, ?_⟩
    rw [h1, h2, Nat.mul_le_mul_left_iff hPos]
    omega

/-! ## 规范核验逐句对照投影（第 48、49、52–57 条全款覆盖） -/

/-- 第 48 条第 1 款：危险区或易发区违规取土挖砂采石处罚。 -/
@[legal_model] def art48PenaltyActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 48 "1"
    "违反本法规定，在崩塌、滑坡危险区或者泥石流易发区从事取土、挖砂、采石等可能造成水土流失的活动的，由县级以上地方人民政府水行政主管部门责令停止违法行为，没收违法所得，对个人处一千元以上一万元以下的罚款，对单位处二万元以上二十万元以下的罚款。").literalModel
    "危险区或易发区违规活动责令停止、没收违法所得并按主体幅度罚款。" "精确整数分幅度及 20 倍关系见本模块 art48FineAdmissible；单位幅度详见原句。" [.constrain, .discipline]

@[legal_model] def art48PenaltyTerms : LegalModel.EnumerationMapping art48PenaltyActions :=
  art48PenaltyActions.mapSingleExplicit "违反本法规定，在崩塌、滑坡危险区或者泥石流易发区从事取土、挖砂、采石等可能造成水土流失的活动的，由县级以上地方人民政府水行政主管部门责令停止违法行为，没收违法所得，对个人处一千元以上一万元以下的罚款，对单位处二万元以上二十万元以下的罚款。" [.constrain, .discipline]

@[norm_projection] def art48PenaltyProjection : LegalModel.EnumerationProjection art48PenaltyActions :=
  art48PenaltyTerms.statement .penalty "违反本法规定，在崩塌、滑坡危险区或者泥石流易发区从事取土、挖砂、采石等可能造成水土流失的活动的个人"
    (decode := art48PenaltyTerms.decodeExact "责令停止违法行为，没收违法所得，处一千元以上一万元以下的罚款"
      "违反本法规定，在崩塌、滑坡危险区或者泥石流易发区从事取土、挖砂、采石等可能造成水土流失的活动的，由县级以上地方人民政府水行政主管部门责令停止违法行为，没收违法所得，对个人处一千元以上一万元以下的罚款，对单位处二万元以上二十万元以下的罚款。")
    (prerequisites := ["在崩塌、滑坡危险区或者泥石流易发区从事取土、挖砂、采石等可能造成水土流失的活动"])
    (quantityConstraint := some "一千元以上一万元以下")

/-- 第 49 条第 1 款：陡坡地或植物保护带违规开垦开发处罚。 -/
@[legal_model] def art49PenaltyActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 49 "1"
    "违反本法规定，在禁止开垦坡度以上陡坡地开垦种植农作物，或者在禁止开垦、开发的植物保护带内开垦、开发的，由县级以上地方人民政府水行政主管部门责令停止违法行为，采取退耕、恢复植被等补救措施；按照开垦或者开发面积，可以对个人处每平方米二元以下的罚款、对单位处每平方米十元以下的罚款。").literalModel
    "禁止开垦陡坡地或植物保护带违规开垦开发责令停止补救并可按面积罚款。" "精确整数按面积罚款上限见本模块 art49FineAdmissible。" [.constrain, .discipline]

@[legal_model] def art49PenaltyTerms : LegalModel.EnumerationMapping art49PenaltyActions :=
  art49PenaltyActions.mapSingleExplicit "违反本法规定，在禁止开垦坡度以上陡坡地开垦种植农作物，或者在禁止开垦、开发的植物保护带内开垦、开发的，由县级以上地方人民政府水行政主管部门责令停止违法行为，采取退耕、恢复植被等补救措施；按照开垦或者开发面积，可以对个人处每平方米二元以下的罚款、对单位处每平方米十元以下的罚款。" [.constrain, .discipline]

@[norm_projection] def art49PenaltyProjection : LegalModel.EnumerationProjection art49PenaltyActions :=
  art49PenaltyTerms.statement .penalty "县级以上地方人民政府水行政主管部门"
    (decode := art49PenaltyTerms.decodeExact "责令停止违法行为，采取退耕、恢复植被等补救措施；按照开垦或者开发面积，可以对个人处每平方米二元以下的罚款、对单位处每平方米十元以下的罚款"
      "违反本法规定，在禁止开垦坡度以上陡坡地开垦种植农作物，或者在禁止开垦、开发的植物保护带内开垦、开发的，由县级以上地方人民政府水行政主管部门责令停止违法行为，采取退耕、恢复植被等补救措施；按照开垦或者开发面积，可以对个人处每平方米二元以下的罚款、对单位处每平方米十元以下的罚款。")
    (prerequisites := ["违反本法规定，在禁止开垦坡度以上陡坡地开垦种植农作物，或者在禁止开垦、开发的植物保护带内开垦、开发"])
    (quantityConstraint := some "对个人处每平方米二元以下的罚款；对单位处每平方米十元以下的罚款")

/-- 第 52 条第 1 款：林区采伐不依法防流失处罚。 -/
@[legal_model] def art52PenaltyActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 52 "1"
    "在林区采伐林木不依法采取防止水土流失措施的，由县级以上地方人民政府林业主管部门、水行政主管部门责令限期改正，采取补救措施；造成水土流失的，由水行政主管部门按照造成水土流失的面积处每平方米二元以上十元以下的罚款。").literalModel
    "林区采伐未依法防流失责令限期改正，造成流失按面积罚款。" "三值双分量判定见本模块 art52Sanction。" [.takeMeasure, .discipline]

@[legal_model] def art52PenaltyTerms : LegalModel.EnumerationMapping art52PenaltyActions :=
  art52PenaltyActions.mapSingleExplicit "在林区采伐林木不依法采取防止水土流失措施的，由县级以上地方人民政府林业主管部门、水行政主管部门责令限期改正，采取补救措施；造成水土流失的，由水行政主管部门按照造成水土流失的面积处每平方米二元以上十元以下的罚款。" [.takeMeasure, .discipline]

@[norm_projection] def art52PenaltyProjection : LegalModel.EnumerationProjection art52PenaltyActions :=
  art52PenaltyTerms.statement .penalty "县级以上地方人民政府林业主管部门、水行政主管部门"
    (decode := art52PenaltyTerms.decodeExact "责令限期改正，采取补救措施；造成水土流失的，由水行政主管部门按照造成水土流失的面积处每平方米二元以上十元以下的罚款"
      "在林区采伐林木不依法采取防止水土流失措施的，由县级以上地方人民政府林业主管部门、水行政主管部门责令限期改正，采取补救措施；造成水土流失的，由水行政主管部门按照造成水土流失的面积处每平方米二元以上十元以下的罚款。")
    (prerequisites := ["在林区采伐林木不依法采取防止水土流失措施"])
    (quantityConstraint := some "造成水土流失的，处每平方米二元以上十元以下的罚款")

/-- 第 53 条第 1 款：方案报批违法责令补办及逾期罚款。 -/
@[legal_model] def art53PenaltyActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 53 "1"
    "违反本法规定，有下列行为之一的，由县级以上人民政府水行政主管部门责令停止违法行为，限期补办手续；逾期不补办手续的，处五万元以上五十万元以下的罚款；对生产建设单位直接负责的主管人员和其他直接责任人员依法给予处分：").literalModel
    "三项方案报批违法先责令停止限期补办，逾期不补办方处 5–50 万元罚款。" "三值双分量判定与第 54 条对比见本模块 art53Sanction。" [.constrain, .discipline]

@[legal_model] def art53PenaltyTerms : LegalModel.EnumerationMapping art53PenaltyActions :=
  art53PenaltyActions.mapSingleExplicit "违反本法规定，有下列行为之一的，由县级以上人民政府水行政主管部门责令停止违法行为，限期补办手续；逾期不补办手续的，处五万元以上五十万元以下的罚款；对生产建设单位直接负责的主管人员和其他直接责任人员依法给予处分：" [.constrain, .discipline]

@[norm_projection] def art53PenaltyProjection : LegalModel.EnumerationProjection art53PenaltyActions :=
  art53PenaltyTerms.statement .penalty "县级以上人民政府水行政主管部门"
    (decode := art53PenaltyTerms.decodeExact "责令停止违法行为，限期补办手续；逾期不补办手续的，处五万元以上五十万元以下的罚款；对生产建设单位直接负责的主管人员和其他直接责任人员依法给予处分"
      "违反本法规定，有下列行为之一的，由县级以上人民政府水行政主管部门责令停止违法行为，限期补办手续；逾期不补办手续的，处五万元以上五十万元以下的罚款；对生产建设单位直接负责的主管人员和其他直接责任人员依法给予处分：")
    (prerequisites := ["违反本法规定，有下列行为之一：（一）依法应当编制水土保持方案的生产建设项目，未编制水土保持方案或者编制的水土保持方案未经批准而开工建设的；（二）生产建设项目的地点、规模发生重大变化，未补充、修改水土保持方案或者补充、修改的水土保持方案未经原审批机关批准的；（三）水土保持方案实施过程中，未经原审批机关批准，对水土保持措施作出重大变更的"])
    (proceduralTiming := some "逾期不补办手续")
    (quantityConstraint := some "五万元以上五十万元以下的罚款")

/-- 第 54 条第 1 款：未验收或不合格投产使用处罚。 -/
@[legal_model] def art54PenaltyActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 54 "1"
    "违反本法规定，水土保持设施未经验收或者验收不合格将生产建设项目投产使用的，由县级以上人民政府水行政主管部门责令停止生产或者使用，直至验收合格，并处五万元以上五十万元以下的罚款。").literalModel
    "未验收或不合格投产使用直接责令停产使用并处 5–50 万元罚款。" "三值双分量判定与第 53 条对比见本模块 art54Sanction。" [.constrain, .discipline]

@[legal_model] def art54PenaltyTerms : LegalModel.EnumerationMapping art54PenaltyActions :=
  art54PenaltyActions.mapSingleExplicit "违反本法规定，水土保持设施未经验收或者验收不合格将生产建设项目投产使用的，由县级以上人民政府水行政主管部门责令停止生产或者使用，直至验收合格，并处五万元以上五十万元以下的罚款。" [.constrain, .discipline]

@[norm_projection] def art54PenaltyProjection : LegalModel.EnumerationProjection art54PenaltyActions :=
  art54PenaltyTerms.statement .penalty "县级以上人民政府水行政主管部门"
    (decode := art54PenaltyTerms.decodeExact "责令停止生产或者使用，直至验收合格，并处五万元以上五十万元以下的罚款"
      "违反本法规定，水土保持设施未经验收或者验收不合格将生产建设项目投产使用的，由县级以上人民政府水行政主管部门责令停止生产或者使用，直至验收合格，并处五万元以上五十万元以下的罚款。")
    (prerequisites := ["违反本法规定，水土保持设施未经验收或者验收不合格将生产建设项目投产使用"])
    (quantityConstraint := some "五万元以上五十万元以下的罚款")

/-- 第 55 条第 1 款：专门存放地外倾倒弃渣处罚与代清理。 -/
@[legal_model] def art55PenaltyActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 55 "1"
    "违反本法规定，在水土保持方案确定的专门存放地以外的区域倾倒砂、石、土、矸石、尾矿、废渣等的，由县级以上地方人民政府水行政主管部门责令停止违法行为，限期清理，按照倾倒数量处每立方米十元以上二十元以下的罚款；逾期仍不清理的，县级以上地方人民政府水行政主管部门可以指定有清理能力的单位代为清理，所需费用由违法行为人承担。").literalModel
    "专门存放地外倾倒弃渣按立方米罚款，逾期仍不清理可指定代清理。" "三值双分量判定见本模块 art55Sanction。" [.constrain, .discipline, .assign]

@[legal_model] def art55PenaltyTerms : LegalModel.EnumerationMapping art55PenaltyActions :=
  art55PenaltyActions.mapSingleExplicit "违反本法规定，在水土保持方案确定的专门存放地以外的区域倾倒砂、石、土、矸石、尾矿、废渣等的，由县级以上地方人民政府水行政主管部门责令停止违法行为，限期清理，按照倾倒数量处每立方米十元以上二十元以下的罚款；逾期仍不清理的，县级以上地方人民政府水行政主管部门可以指定有清理能力的单位代为清理，所需费用由违法行为人承担。" [.constrain, .discipline, .assign]

@[norm_projection] def art55PenaltyProjection : LegalModel.EnumerationProjection art55PenaltyActions :=
  art55PenaltyTerms.statement .penalty "县级以上地方人民政府水行政主管部门"
    (decode := art55PenaltyTerms.decodeExact "责令停止违法行为，限期清理，按照倾倒数量处每立方米十元以上二十元以下的罚款；逾期仍不清理的，可以指定有清理能力的单位代为清理，所需费用由违法行为人承担"
      "违反本法规定，在水土保持方案确定的专门存放地以外的区域倾倒砂、石、土、矸石、尾矿、废渣等的，由县级以上地方人民政府水行政主管部门责令停止违法行为，限期清理，按照倾倒数量处每立方米十元以上二十元以下的罚款；逾期仍不清理的，县级以上地方人民政府水行政主管部门可以指定有清理能力的单位代为清理，所需费用由违法行为人承担。")
    (prerequisites := ["违反本法规定，在水土保持方案确定的专门存放地以外的区域倾倒砂、石、土、矸石、尾矿、废渣等"])
    (proceduralTiming := some "逾期仍不清理")
    (quantityConstraint := some "每立方米十元以上二十元以下的罚款")

/-- 第 56 条第 1 款：造成流失不治理限期治理与代治理。 -/
@[legal_model] def art56PenaltyActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 56 "1"
    "违反本法规定，开办生产建设项目或者从事其他生产建设活动造成水土流失，不进行治理的，由县级以上人民政府水行政主管部门责令限期治理；逾期仍不治理的，县级以上人民政府水行政主管部门可以指定有治理能力的单位代为治理，所需费用由违法行为人承担。").literalModel
    "造成水土流失不治理责令限期治理，逾期仍不治理可指定代治理。" "三值双分量判定见本模块 art56Sanction。" [.takeMeasure, .assign]

@[legal_model] def art56PenaltyTerms : LegalModel.EnumerationMapping art56PenaltyActions :=
  art56PenaltyActions.mapSingleExplicit "违反本法规定，开办生产建设项目或者从事其他生产建设活动造成水土流失，不进行治理的，由县级以上人民政府水行政主管部门责令限期治理；逾期仍不治理的，县级以上人民政府水行政主管部门可以指定有治理能力的单位代为治理，所需费用由违法行为人承担。" [.takeMeasure, .assign]

@[norm_projection] def art56PenaltyProjection : LegalModel.EnumerationProjection art56PenaltyActions :=
  art56PenaltyTerms.statement .penalty "县级以上人民政府水行政主管部门"
    (decode := art56PenaltyTerms.decodeExact "责令限期治理；逾期仍不治理的，可以指定有治理能力的单位代为治理，所需费用由违法行为人承担"
      "违反本法规定，开办生产建设项目或者从事其他生产建设活动造成水土流失，不进行治理的，由县级以上人民政府水行政主管部门责令限期治理；逾期仍不治理的，县级以上人民政府水行政主管部门可以指定有治理能力的单位代为治理，所需费用由违法行为人承担。")
    (prerequisites := ["违反本法规定，开办生产建设项目或者从事其他生产建设活动造成水土流失，不进行治理"])
    (proceduralTiming := some "逾期仍不治理")

/-- 第 57 条第 1 款：拒缴补偿费滞纳金及罚款。 -/
@[legal_model] def art57PenaltyActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 57 "1"
    "违反本法规定，拒不缴纳水土保持补偿费的，由县级以上人民政府水行政主管部门责令限期缴纳；逾期不缴纳的，自滞纳之日起按日加收滞纳部分万分之五的滞纳金，可以处应缴水土保持补偿费三倍以下的罚款。").literalModel
    "拒缴补偿费责令限期缴纳，逾期加收日万分之五滞纳金并可处三倍以下罚款。" "精确交叉相乘及 2,000 日提示定理见本模块 art57Sanction。" [.discipline]

@[legal_model] def art57PenaltyTerms : LegalModel.EnumerationMapping art57PenaltyActions :=
  art57PenaltyActions.mapSingleExplicit "违反本法规定，拒不缴纳水土保持补偿费的，由县级以上人民政府水行政主管部门责令限期缴纳；逾期不缴纳的，自滞纳之日起按日加收滞纳部分万分之五的滞纳金，可以处应缴水土保持补偿费三倍以下的罚款。" [.discipline]

@[norm_projection] def art57PenaltyProjection : LegalModel.EnumerationProjection art57PenaltyActions :=
  art57PenaltyTerms.statement .penalty "县级以上人民政府水行政主管部门"
    (decode := art57PenaltyTerms.decodeExact "责令限期缴纳；逾期不缴纳的，自滞纳之日起按日加收滞纳部分万分之五的滞纳金，可以处应缴水土保持补偿费三倍以下的罚款"
      "违反本法规定，拒不缴纳水土保持补偿费的，由县级以上人民政府水行政主管部门责令限期缴纳；逾期不缴纳的，自滞纳之日起按日加收滞纳部分万分之五的滞纳金，可以处应缴水土保持补偿费三倍以下的罚款。")
    (prerequisites := ["违反本法规定，拒不缴纳水土保持补偿费"])
    (proceduralTiming := some "逾期不缴纳")
    (quantityConstraint := some "按日加收滞纳部分万分之五的滞纳金；可以处应缴水土保持补偿费三倍以下的罚款")

/-- 第 53 条第（一）项：未编或未经批准开工建设。 -/
@[legal_model] def art53Item1Actions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 53 "1.1"
    "（一）依法应当编制水土保持方案的生产建设项目，未编制水土保持方案或者编制的水土保持方案未经批准而开工建设的；").literalModel
    "第 53 条第（一）项违法情形。" "三值判定见 art53Sanction。" [.constrain]

@[legal_model] def art53Item1Terms : LegalModel.EnumerationMapping art53Item1Actions :=
  art53Item1Actions.mapSingleExplicit "（一）依法应当编制水土保持方案的生产建设项目，未编制水土保持方案或者编制的水土保持方案未经批准而开工建设的；" [.constrain]

/-- 第 53 条第（二）项：地点规模重大变化未补修或未经原审批机关批准。 -/
@[legal_model] def art53Item2Actions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 53 "1.2"
    "（二）生产建设项目的地点、规模发生重大变化，未补充、修改水土保持方案或者补充、修改的水土保持方案未经原审批机关批准的；").literalModel
    "第 53 条第（二）项违法情形。" "三值判定见 art53Sanction。" [.constrain]

@[legal_model] def art53Item2Terms : LegalModel.EnumerationMapping art53Item2Actions :=
  art53Item2Actions.mapSingleExplicit "（二）生产建设项目的地点、规模发生重大变化，未补充、修改水土保持方案或者补充、修改的水土保持方案未经原审批机关批准的；" [.constrain]

/-- 第 53 条第（三）项：未经原审批机关批准对水土保持措施作出重大变更。 -/
@[legal_model] def art53Item3Actions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 53 "1.3"
    "（三）水土保持方案实施过程中，未经原审批机关批准，对水土保持措施作出重大变更的。").literalModel
    "第 53 条第（三）项违法情形。" "三值判定见 art53Sanction。" [.constrain]

@[legal_model] def art53Item3Terms : LegalModel.EnumerationMapping art53Item3Actions :=
  art53Item3Actions.mapSingleExplicit "（三）水土保持方案实施过程中，未经原审批机关批准，对水土保持措施作出重大变更的。" [.constrain]

end CnLaw.Semantics.Ecology.SoilAndWaterConservation.Liability

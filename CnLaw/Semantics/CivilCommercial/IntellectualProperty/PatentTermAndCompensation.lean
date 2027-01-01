import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第四十二条：专利权期限与期限补偿

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第四十二条分三款：

第一款：发明专利权的期限为二十年，实用新型专利权的期限为十年，外观设计专利权的期限为十五年，均自申请日起计算。

第二款：自发明专利申请日起满四年，且自实质审查请求之日起满三年后授予发明专利权的，国务院专利行政部门应专利权人的请求，就发明专利在授权过程中的不合理延迟给予专利权期限补偿，但由申请人引起的不合理延迟除外。

第三款：为补偿新药上市审评审批占用的时间，对在中国获得上市许可的新药相关发明专利，国务院专利行政部门应专利权人的请求给予专利权期限补偿。补偿期限不超过五年，新药批准上市后总有效专利权期限不超过十四年。

本模块建模要点：
- 第1款分三个模型精确刻画发明 20 年、实用新型 10 年、外观设计 15 年期限及自申请日起计算（精确 Nat 临界值 20/10/15）。
- 第2款精确刻画自申请日起满 4 年且自实质审查请求日起满 3 年、专利权人请求、授权过程中存在不合理延迟且非申请人引起时给予补偿（精确 Nat 临界值 4/3）。
- 第3款精确刻画新药上市许可、专利权人请求、给予补偿，并限制补偿期限不超过 5 年且批准上市后总有效专利权期限不超过 14 年（精确 Nat 临界值 5/14）。
本模块不认定立法缺陷；申请日、实质审查请求日、上市许可及延迟成因，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTermAndCompensation

open CnLaw CnLaw.Organization

@[legal_model] structure InventionTermFacts where
  /-- 自申请日起计算。 -/
  termCalculatedFromFilingDate : FactStatus
  /-- 发明专利权期限年数。 -/
  inventionTermYears : Nat
  deriving DecidableEq, Repr

@[legal_model] def art42InventionTerm :
    LegalModel (InventionTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 42 "1"
       "发明专利权的期限为二十年，实用新型专利权的期限为十年，外观设计专利权的期限为十五年，均自申请日起计算。"
     methods := [.literal]
     conclusion := "自申请日起计算 ∧ 期限年数＝20 → 发明专利权期限要求成立。"
     scopeNote := "只核第42条第1款发明专利期限：申请日及期限起算由外部事实或有权解释核定；精确 Nat 临界值 20。"
     externalFacts := ["是否自申请日起计算", "发明专利权期限年数"] },
   fun f =>
     f.termCalculatedFromFilingDate.and
       (FactStatus.ofBool (decide (f.inventionTermYears = 20)))⟩

theorem art42_invention_term_iff (f : InventionTermFacts) :
    art42InventionTerm.expected f = .established ↔
      (f.termCalculatedFromFilingDate = .established ∧ f.inventionTermYears = 20) := by
  unfold art42InventionTerm
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art42_invention_term_negated_iff (f : InventionTermFacts) :
    art42InventionTerm.expected f = .negated ↔
      (f.termCalculatedFromFilingDate = .negated ∨ f.inventionTermYears ≠ 20) := by
  unfold art42InventionTerm
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]

theorem art42_invention_term_edges :
    art42InventionTerm.expected ⟨.established, 19⟩ = .negated ∧
    art42InventionTerm.expected ⟨.established, 20⟩ = .established ∧
    art42InventionTerm.expected ⟨.established, 21⟩ = .negated ∧
    art42InventionTerm.expected ⟨.negated, 20⟩ = .negated ∧
    art42InventionTerm.expected ⟨.undetermined, 20⟩ = .undetermined := by
  decide

@[legal_model] structure UtilityModelTermFacts where
  /-- 自申请日起计算。 -/
  termCalculatedFromFilingDate : FactStatus
  /-- 实用新型专利权期限年数。 -/
  utilityModelTermYears : Nat
  deriving DecidableEq, Repr

@[legal_model] def art42UtilityModelTerm :
    LegalModel (UtilityModelTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 42 "1"
       "发明专利权的期限为二十年，实用新型专利权的期限为十年，外观设计专利权的期限为十五年，均自申请日起计算。"
     methods := [.literal]
     conclusion := "自申请日起计算 ∧ 期限年数＝10 → 实用新型专利权期限要求成立。"
     scopeNote := "只核第42条第1款实用新型专利期限：申请日及期限起算由外部事实或有权解释核定；精确 Nat 临界值 10。"
     externalFacts := ["是否自申请日起计算", "实用新型专利权期限年数"] },
   fun f =>
     f.termCalculatedFromFilingDate.and
       (FactStatus.ofBool (decide (f.utilityModelTermYears = 10)))⟩

theorem art42_utility_model_term_iff (f : UtilityModelTermFacts) :
    art42UtilityModelTerm.expected f = .established ↔
      (f.termCalculatedFromFilingDate = .established ∧ f.utilityModelTermYears = 10) := by
  unfold art42UtilityModelTerm
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art42_utility_model_term_negated_iff (f : UtilityModelTermFacts) :
    art42UtilityModelTerm.expected f = .negated ↔
      (f.termCalculatedFromFilingDate = .negated ∨ f.utilityModelTermYears ≠ 10) := by
  unfold art42UtilityModelTerm
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]

theorem art42_utility_model_term_edges :
    art42UtilityModelTerm.expected ⟨.established, 9⟩ = .negated ∧
    art42UtilityModelTerm.expected ⟨.established, 10⟩ = .established ∧
    art42UtilityModelTerm.expected ⟨.established, 11⟩ = .negated ∧
    art42UtilityModelTerm.expected ⟨.negated, 10⟩ = .negated ∧
    art42UtilityModelTerm.expected ⟨.undetermined, 10⟩ = .undetermined := by
  decide

@[legal_model] structure DesignTermFacts where
  /-- 自申请日起计算。 -/
  termCalculatedFromFilingDate : FactStatus
  /-- 外观设计专利权期限年数。 -/
  designTermYears : Nat
  deriving DecidableEq, Repr

@[legal_model] def art42DesignTerm :
    LegalModel (DesignTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 42 "1"
       "发明专利权的期限为二十年，实用新型专利权的期限为十年，外观设计专利权的期限为十五年，均自申请日起计算。"
     methods := [.literal]
     conclusion := "自申请日起计算 ∧ 期限年数＝15 → 外观设计专利权期限要求成立。"
     scopeNote := "只核第42条第1款外观设计专利期限：申请日及期限起算由外部事实或有权解释核定；精确 Nat 临界值 15。"
     externalFacts := ["是否自申请日起计算", "外观设计专利权期限年数"] },
   fun f =>
     f.termCalculatedFromFilingDate.and
       (FactStatus.ofBool (decide (f.designTermYears = 15)))⟩

theorem art42_design_term_iff (f : DesignTermFacts) :
    art42DesignTerm.expected f = .established ↔
      (f.termCalculatedFromFilingDate = .established ∧ f.designTermYears = 15) := by
  unfold art42DesignTerm
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art42_design_term_negated_iff (f : DesignTermFacts) :
    art42DesignTerm.expected f = .negated ↔
      (f.termCalculatedFromFilingDate = .negated ∨ f.designTermYears ≠ 15) := by
  unfold art42DesignTerm
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]

theorem art42_design_term_edges :
    art42DesignTerm.expected ⟨.established, 14⟩ = .negated ∧
    art42DesignTerm.expected ⟨.established, 15⟩ = .established ∧
    art42DesignTerm.expected ⟨.established, 16⟩ = .negated ∧
    art42DesignTerm.expected ⟨.negated, 15⟩ = .negated ∧
    art42DesignTerm.expected ⟨.undetermined, 15⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 自发明专利申请日起已满年数。 -/
  yearsSinceInventionApplicationFiling : Nat
  /-- 自实质审查请求之日起已满年数。 -/
  yearsSinceSubstantiveExaminationRequest : Nat
  /-- 专利权人提出期限补偿请求。 -/
  patenteeRequestsTermCompensation : FactStatus
  /-- 授权过程中存在不合理延迟。 -/
  unreasonableDelayInGrantProcessExists : FactStatus
  /-- 该延迟由申请人引起。 -/
  delayCausedByApplicant : FactStatus
  /-- 给予发明专利权期限补偿。 -/
  grantsInventivePatentTermCompensation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 42 "2"
       "自发明专利申请日起满四年，且自实质审查请求之日起满三年后授予发明专利权的，国务院专利行政部门应专利权人的请求，就发明专利在授权过程中的不合理延迟给予专利权期限补偿，但由申请人引起的不合理延迟除外。"
     methods := [.literal]
     conclusion := "申请日满4年且实审请求日满3年 ∧ 专利权人请求 ∧ 存在不合理延迟 ∧ 非申请人引起时，应给予发明专利权期限补偿；前提不成立视为未触发。"
     scopeNote := "只核第42条第2款授权延迟补偿：申请日、实质审查请求日、授予日、不合理延迟及申请人引起延迟的认定由外部事实或有权解释核定；精确 Nat 临界值 4 与 3。"
     externalFacts := ["自发明专利申请日起已满年数", "自实质审查请求之日起已满年数", "专利权人是否请求期限补偿", "授权过程中是否存在不合理延迟", "延迟是否由申请人引起", "是否给予专利期限补偿"] },
   fun f =>
     ((FactStatus.ofBool (decide (4 ≤ f.yearsSinceInventionApplicationFiling ∧
         3 ≤ f.yearsSinceSubstantiveExaminationRequest))).and
        f.patenteeRequestsTermCompensation).and
        (f.unreasonableDelayInGrantProcessExists.and
          f.delayCausedByApplicant.not) |>.not.or
        f.grantsInventivePatentTermCompensation⟩

theorem art42_paragraph2_iff (f : Paragraph2Facts) :
    art42Paragraph2.expected f = .established ↔
      (f.yearsSinceInventionApplicationFiling < 4 ∨
        f.yearsSinceSubstantiveExaminationRequest < 3 ∨
        f.patenteeRequestsTermCompensation = .negated ∨
        f.unreasonableDelayInGrantProcessExists = .negated ∨
        f.delayCausedByApplicant = .established ∨
        f.grantsInventivePatentTermCompensation = .established) := by
  unfold art42Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
    FactStatus.ofBool_eq_negated_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  grind

theorem art42_paragraph2_negated_iff (f : Paragraph2Facts) :
    art42Paragraph2.expected f = .negated ↔
      (4 ≤ f.yearsSinceInventionApplicationFiling ∧
        3 ≤ f.yearsSinceSubstantiveExaminationRequest ∧
        f.patenteeRequestsTermCompensation = .established ∧
        f.unreasonableDelayInGrantProcessExists = .established ∧
        f.delayCausedByApplicant = .negated ∧
        f.grantsInventivePatentTermCompensation = .negated) := by
  unfold art42Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]
  grind

theorem art42_paragraph2_edges :
    art42Paragraph2.expected ⟨4, 3, .established, .established, .negated, .established⟩ = .established ∧
    art42Paragraph2.expected ⟨5, 4, .established, .established, .negated, .established⟩ = .established ∧
    art42Paragraph2.expected ⟨3, 3, .established, .established, .negated, .negated⟩ = .established ∧
    art42Paragraph2.expected ⟨4, 2, .established, .established, .negated, .negated⟩ = .established ∧
    art42Paragraph2.expected ⟨4, 3, .established, .established, .negated, .negated⟩ = .negated ∧
    art42Paragraph2.expected ⟨4, 3, .negated, .established, .negated, .negated⟩ = .established ∧
    art42Paragraph2.expected ⟨4, 3, .established, .established, .established, .negated⟩ = .established ∧
    art42Paragraph2.expected ⟨4, 3, .established, .negated, .negated, .negated⟩ = .established ∧
    art42Paragraph2.expected ⟨4, 3, .established, .established, .negated, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 在中国获得上市许可的新药相关发明专利。 -/
  newDrugRelatedInventionPatentObtainedMarketingApprovalInChina : FactStatus
  /-- 专利权人提出期限补偿请求。 -/
  patenteeRequestsTermCompensation : FactStatus
  /-- 给予新药相关发明专利期限补偿。 -/
  grantsNewDrugPatentTermCompensation : FactStatus
  /-- 补偿期限年数。 -/
  compensationPeriodYears : Nat
  /-- 新药批准上市后总有效专利权期限年数。 -/
  totalEffectivePatentTermYearsAfterMarketingApproval : Nat
  deriving DecidableEq, Repr

@[legal_model] def art42Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 42 "3"
       "为补偿新药上市审评审批占用的时间，对在中国获得上市许可的新药相关发明专利，国务院专利行政部门应专利权人的请求给予专利权期限补偿。补偿期限不超过五年，新药批准上市后总有效专利权期限不超过十四年。"
     methods := [.literal]
     conclusion := "新药在中国获得上市许可 ∧ 专利权人请求时，给予补偿 ∧ 补偿期限≤5年 ∧ 批准上市后总有效专利权期限≤14年 全部成立 → 第3款要求成立；前提不成立视为未触发。"
     scopeNote := "只核第42条第3款新药专利期限补偿：上市许可、新药相关发明专利、专利权人请求及补偿期限的认定由外部事实或有权解释核定；精确 Nat 临界值 5 年与 14 年。"
     externalFacts := ["是否在中国获得上市许可的新药相关发明专利", "专利权人是否请求期限补偿", "是否给予期限补偿", "补偿期限年数", "新药批准上市后总有效专利权期限年数"] },
   fun f =>
     (f.newDrugRelatedInventionPatentObtainedMarketingApprovalInChina.and
        f.patenteeRequestsTermCompensation).not.or
       (f.grantsNewDrugPatentTermCompensation.and
         ((FactStatus.ofBool (decide (f.compensationPeriodYears ≤ 5))).and
           (FactStatus.ofBool (decide (f.totalEffectivePatentTermYearsAfterMarketingApproval ≤ 14)))))⟩

theorem art42_paragraph3_iff (f : Paragraph3Facts) :
    art42Paragraph3.expected f = .established ↔
      (f.newDrugRelatedInventionPatentObtainedMarketingApprovalInChina = .negated ∨
        f.patenteeRequestsTermCompensation = .negated ∨
        (f.grantsNewDrugPatentTermCompensation = .established ∧
          f.compensationPeriodYears ≤ 5 ∧
          f.totalEffectivePatentTermYearsAfterMarketingApproval ≤ 14)) := by
  unfold art42Paragraph3
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]
  grind

theorem art42_paragraph3_negated_iff (f : Paragraph3Facts) :
    art42Paragraph3.expected f = .negated ↔
      (f.newDrugRelatedInventionPatentObtainedMarketingApprovalInChina = .established ∧
        f.patenteeRequestsTermCompensation = .established ∧
        (f.grantsNewDrugPatentTermCompensation = .negated ∨
          f.compensationPeriodYears > 5 ∨
          f.totalEffectivePatentTermYearsAfterMarketingApproval > 14)) := by
  unfold art42Paragraph3
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  grind

theorem art42_paragraph3_edges :
    art42Paragraph3.expected ⟨.negated, .negated, .negated, 6, 15⟩ = .established ∧
    art42Paragraph3.expected ⟨.established, .established, .established, 4, 10⟩ = .established ∧
    art42Paragraph3.expected ⟨.established, .established, .established, 5, 14⟩ = .established ∧
    art42Paragraph3.expected ⟨.established, .established, .negated, 5, 14⟩ = .negated ∧
    art42Paragraph3.expected ⟨.established, .established, .established, 6, 14⟩ = .negated ∧
    art42Paragraph3.expected ⟨.established, .established, .established, 5, 15⟩ = .negated ∧
    art42Paragraph3.expected ⟨.undetermined, .established, .established, 5, 14⟩ = .established ∧
    art42Paragraph3.expected ⟨.undetermined, .established, .negated, 5, 14⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art42InventionTerm.reading.source.provision.article.base,
        art42InventionTerm.reading.source.provision.paragraph),
     (art42UtilityModelTerm.reading.source.provision.article.base,
        art42UtilityModelTerm.reading.source.provision.paragraph),
     (art42DesignTerm.reading.source.provision.article.base,
        art42DesignTerm.reading.source.provision.paragraph),
     (art42Paragraph2.reading.source.provision.article.base,
        art42Paragraph2.reading.source.provision.paragraph),
     (art42Paragraph3.reading.source.provision.article.base,
        art42Paragraph3.reading.source.provision.paragraph)] =
      [(42, "1"), (42, "1"), (42, "1"), (42, "2"), (42, "3")] := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTermAndCompensation

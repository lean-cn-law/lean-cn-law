import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第九条：按污染当量数排序征收及项目数调整

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第九条分三款：

第一款：每一排放口或者没有排放口的应税大气污染物，按照污染当量数从大到小排序，对前三项污染物征收环境保护税。

第二款：每一排放口的应税水污染物，按照本法所附《应税污染物和当量值表》，区分第一类水污染物和其他类水污染物，按照污染当量数从大到小排序，对第一类水污染物按照前五项征收环境保护税，对其他类水污染物按照前三项征收环境保护税。

第三款：省、自治区、直辖市人民政府根据本地区污染物减排的特殊需要，可以增加同一排放口征收环境保护税的应税污染物项目数，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。

本模块按款分别建模：
- 第1款：排序成立且大气应税污染物征收项数等于 `min 3 可征项数`（精确 Nat，前三项）。
- 第2款：排序成立，第一类水污染物征收项数等于 `min 5 可征项数`，其他类水污染物征收项数等于 `min 3 可征项数`（精确 Nat）。
- 第3款：增加项目数情形下，须具备特殊需要、报同级人大常委会决定并报全国人大常委会和国务院备案。

本模块不认定立法缺陷；污染物排序、当量数、可征项数及决定、备案事实，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 应税大气污染物按照污染当量数从大到小排序。 -/
  rankedByEquivalentQuantityDescending : FactStatus
  /-- 本排放口或无所排放口的可征大气污染物项数。 -/
  availableTaxableAirPollutants : Nat
  /-- 实际征收环境保护税的大气污染物项数。 -/
  taxedAirPollutants : Nat
  deriving DecidableEq, Repr

@[legal_model] def art9Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 9 "1"
       "每一排放口或者没有排放口的应税大气污染物，按照污染当量数从大到小排序，对前三项污染物征收环境保护税。"
     methods := [.literal]
     conclusion := "按污染当量数从大到小排序 ∧ 征税项数等于 min 3 可征项数（即前三项）的，第9条第1款要求成立。"
     scopeNote := "只核第9条第1款排序及前三项征收：污染当量数、可征项数与实际征税项数的认定由外部事实或有权解释核定；不足三项时按可征项数征收，精确 Nat 刻画临界值 3。"
     externalFacts := ["大气污染物是否按污染当量数从大到小排序", "可征大气污染物项数", "实际征税大气污染物项数"] },
   fun f =>
     f.rankedByEquivalentQuantityDescending.and
       (FactStatus.ofBool (decide (f.taxedAirPollutants = Nat.min 3 f.availableTaxableAirPollutants)))⟩

theorem art9_paragraph1_iff (f : Paragraph1Facts) :
    art9Paragraph1.expected f = .established ↔
      (f.rankedByEquivalentQuantityDescending = .established ∧
        f.taxedAirPollutants = Nat.min 3 f.availableTaxableAirPollutants) := by
  unfold art9Paragraph1
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]

theorem art9_paragraph1_negated_iff (f : Paragraph1Facts) :
    art9Paragraph1.expected f = .negated ↔
      (f.rankedByEquivalentQuantityDescending = .negated ∨
        f.taxedAirPollutants ≠ Nat.min 3 f.availableTaxableAirPollutants) := by
  unfold art9Paragraph1
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]

theorem art9_paragraph1_edges :
    art9Paragraph1.expected ⟨.established, 0, 0⟩ = .established ∧
    art9Paragraph1.expected ⟨.established, 2, 2⟩ = .established ∧
    art9Paragraph1.expected ⟨.established, 3, 3⟩ = .established ∧
    art9Paragraph1.expected ⟨.established, 4, 3⟩ = .established ∧
    art9Paragraph1.expected ⟨.established, 4, 4⟩ = .negated ∧
    art9Paragraph1.expected ⟨.established, 2, 1⟩ = .negated ∧
    art9Paragraph1.expected ⟨.negated, 4, 3⟩ = .negated ∧
    art9Paragraph1.expected ⟨.undetermined, 4, 3⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 应税水污染物按照污染当量数从大到小排序。 -/
  rankedByEquivalentQuantityDescending : FactStatus
  /-- 第一类水污染物可征项数。 -/
  availableClassIWaterPollutants : Nat
  /-- 第一类水污染物实际征税项数。 -/
  taxedClassIWaterPollutants : Nat
  /-- 其他类水污染物可征项数。 -/
  availableOtherClassWaterPollutants : Nat
  /-- 其他类水污染物实际征税项数。 -/
  taxedOtherClassWaterPollutants : Nat
  deriving DecidableEq, Repr

@[legal_model] def art9Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 9 "2"
       "每一排放口的应税水污染物，按照本法所附《应税污染物和当量值表》，区分第一类水污染物和其他类水污染物，按照污染当量数从大到小排序，对第一类水污染物按照前五项征收环境保护税，对其他类水污染物按照前三项征收环境保护税。"
     methods := [.literal]
     conclusion := "按污染当量数从大到小排序 ∧ 第一类水污染物征税项数等于 min 5 可征项数 ∧ 其他类水污染物征税项数等于 min 3 可征项数 的，第9条第2款要求成立。"
     scopeNote := "只核第9条第2款分类排序及前五项、前三项征收：第一类与其他类区分依所附《应税污染物和当量值表》，各项当量数与可征项数由外部事实或有权解释核定；不足项数时按可征项数征收，精确 Nat 刻画临界值 5 与 3。"
     externalFacts := ["水污染物是否按污染当量数从大到小排序", "第一类水污染物可征项数与实际征税项数", "其他类水污染物可征项数与实际征税项数"] },
   fun f =>
     (f.rankedByEquivalentQuantityDescending.and
        (FactStatus.ofBool (decide (f.taxedClassIWaterPollutants = Nat.min 5 f.availableClassIWaterPollutants)))).and
        (FactStatus.ofBool (decide (f.taxedOtherClassWaterPollutants = Nat.min 3 f.availableOtherClassWaterPollutants)))⟩

theorem art9_paragraph2_iff (f : Paragraph2Facts) :
    art9Paragraph2.expected f = .established ↔
      (f.rankedByEquivalentQuantityDescending = .established ∧
        f.taxedClassIWaterPollutants = Nat.min 5 f.availableClassIWaterPollutants ∧
        f.taxedOtherClassWaterPollutants = Nat.min 3 f.availableOtherClassWaterPollutants) := by
  unfold art9Paragraph2
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]
  grind

theorem art9_paragraph2_negated_iff (f : Paragraph2Facts) :
    art9Paragraph2.expected f = .negated ↔
      (f.rankedByEquivalentQuantityDescending = .negated ∨
        f.taxedClassIWaterPollutants ≠ Nat.min 5 f.availableClassIWaterPollutants ∨
        f.taxedOtherClassWaterPollutants ≠ Nat.min 3 f.availableOtherClassWaterPollutants) := by
  unfold art9Paragraph2
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
    decide_eq_false_iff_not]
  grind

theorem art9_paragraph2_edges :
    art9Paragraph2.expected ⟨.established, 4, 4, 2, 2⟩ = .established ∧
    art9Paragraph2.expected ⟨.established, 5, 5, 3, 3⟩ = .established ∧
    art9Paragraph2.expected ⟨.established, 6, 5, 4, 3⟩ = .established ∧
    art9Paragraph2.expected ⟨.established, 6, 6, 4, 3⟩ = .negated ∧
    art9Paragraph2.expected ⟨.established, 5, 5, 4, 4⟩ = .negated ∧
    art9Paragraph2.expected ⟨.established, 5, 5, 3, 2⟩ = .negated ∧
    art9Paragraph2.expected ⟨.negated, 6, 5, 4, 3⟩ = .negated ∧
    art9Paragraph2.expected ⟨.undetermined, 6, 5, 4, 3⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 根据本地区污染物减排的特殊需要。 -/
  hasSpecialNeedForLocalPollutantEmissionReduction : FactStatus
  /-- 省级政府增加同一排放口征收环境保护税的应税污染物项目数。 -/
  increasesTaxablePollutantItemCountAtSameDischargeOutlet : FactStatus
  /-- 报同级人民代表大会常务委员会决定。 -/
  submittedToSameLevelPeoplesCongressStandingCommitteeForDecision : FactStatus
  /-- 报全国人民代表大会常务委员会和国务院备案。 -/
  reportedToNPCStandingCommitteeAndStateCouncilForFiling : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 9 "3"
       "省、自治区、直辖市人民政府根据本地区污染物减排的特殊需要，可以增加同一排放口征收环境保护税的应税污染物项目数，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"
     methods := [.literal]
     conclusion := "省级政府增加同一排放口应税污染物项目数的，须具备特殊需要 ∧ 报同级人大常委会决定 ∧ 报全国人大常委会和国务院备案；未增加项目数的视为未触发。"
     scopeNote := "只核第9条第3款增加项目数的条件与程序：“可以增加”为授权性规范；特殊需要、同级人大常委会决定及备案的认定由外部事实或有权解释核定；未增加项目数时不触发本款程序要求。"
     externalFacts := ["是否有本地区污染物减排的特殊需要", "是否增加同一排放口应税污染物项目数", "是否报同级人大常委会决定", "是否报全国人大常委会和国务院备案"] },
   fun f =>
     f.increasesTaxablePollutantItemCountAtSameDischargeOutlet.not.or
       (f.hasSpecialNeedForLocalPollutantEmissionReduction.and
         (f.submittedToSameLevelPeoplesCongressStandingCommitteeForDecision.and
           f.reportedToNPCStandingCommitteeAndStateCouncilForFiling))⟩

theorem art9_paragraph3_iff (f : Paragraph3Facts) :
    art9Paragraph3.expected f = .established ↔
      (f.increasesTaxablePollutantItemCountAtSameDischargeOutlet = .negated ∨
        (f.hasSpecialNeedForLocalPollutantEmissionReduction = .established ∧
          f.submittedToSameLevelPeoplesCongressStandingCommitteeForDecision = .established ∧
          f.reportedToNPCStandingCommitteeAndStateCouncilForFiling = .established)) := by
  unfold art9Paragraph3
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art9_paragraph3_negated_iff (f : Paragraph3Facts) :
    art9Paragraph3.expected f = .negated ↔
      (f.increasesTaxablePollutantItemCountAtSameDischargeOutlet = .established ∧
        (f.hasSpecialNeedForLocalPollutantEmissionReduction = .negated ∨
          f.submittedToSameLevelPeoplesCongressStandingCommitteeForDecision = .negated ∨
          f.reportedToNPCStandingCommitteeAndStateCouncilForFiling = .negated)) := by
  unfold art9Paragraph3
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art9_paragraph3_edges :
    art9Paragraph3.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art9Paragraph3.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art9Paragraph3.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art9Paragraph3.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art9Paragraph3.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art9Paragraph3.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art9Paragraph3.expected ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art9Paragraph1.reading.source.provision.article.base,
        art9Paragraph1.reading.source.provision.paragraph),
     (art9Paragraph2.reading.source.provision.article.base,
        art9Paragraph2.reading.source.provision.paragraph),
     (art9Paragraph3.reading.source.provision.article.base,
        art9Paragraph3.reading.source.provision.paragraph)] =
      [(9, "1"), (9, "2"), (9, "3")] := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutantSelection

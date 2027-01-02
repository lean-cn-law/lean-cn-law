import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第二十八条：部门监督检查与依法规范开展

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第二十八条：

金融、电信、网信部门依照职责对银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者落实本法规定情况进行监督检查。有关监督检查活动应当依法规范开展。

本模块核验第28条的两组要件：
监督检查：金融、电信、网信部门 ∧ 依照职责对银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者落实本法规定情况进行监督检查 → 第28条第一句要求成立；
依法规范开展：有关监督检查活动 ∧ 依法规范开展 → 第28条第二句要求成立。
“金融、电信、网信部门”“依照职责”“落实本法规定情况”“依法规范开展”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.SupervisionInspection

open CnLaw CnLaw.Organization

/-! ## 一、第28条第一句：依照职责开展监督检查 -/

@[legal_model] structure SupervisionInspectionFacts where
  /-- 金融、电信、网信部门。 -/
  isFinanceTelecomOrCyberspaceDepartment : FactStatus
  /-- 依照职责对银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者落实本法规定情况进行监督检查。 -/
  conductsSupervisionInspection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28SupervisionInspection :
    LegalModel (SupervisionInspectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 28 "1"
       "金融、电信、网信部门依照职责对银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者落实本法规定情况进行监督检查。"
     methods := [.literal]
     conclusion := "属于金融、电信、网信部门 ∧ 依照职责对相关机构、经营者落实本法规定情况进行监督检查的，第28条第一句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第28条第一句监督检查的二要件：“金融、电信、网信部门”“依照职责”“落实本法规定情况”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否金融、电信、网信部门，是否依照职责对相关机构、经营者落实本法规定情况进行监督检查。"] },
   fun f =>
     f.isFinanceTelecomOrCyberspaceDepartment.and f.conductsSupervisionInspection⟩

theorem art28_supervision_inspection_iff (f : SupervisionInspectionFacts) :
    art28SupervisionInspection.expected f = .established ↔
      (f.isFinanceTelecomOrCyberspaceDepartment = .established ∧
        f.conductsSupervisionInspection = .established) := by
  unfold art28SupervisionInspection
  simp only [FactStatus.and_eq_established_iff]

theorem art28_supervision_inspection_negated_iff (f : SupervisionInspectionFacts) :
    art28SupervisionInspection.expected f = .negated ↔
      (f.isFinanceTelecomOrCyberspaceDepartment = .negated ∨
        f.conductsSupervisionInspection = .negated) := by
  unfold art28SupervisionInspection
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_supervision_inspection_edges :
    art28SupervisionInspection.expected ⟨.established, .established⟩ = .established ∧
    art28SupervisionInspection.expected ⟨.negated, .established⟩ = .negated ∧
    art28SupervisionInspection.expected ⟨.established, .negated⟩ = .negated ∧
    art28SupervisionInspection.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第28条第二句：监督检查活动依法规范开展 -/

@[legal_model] structure LawfulInspectionActivitiesFacts where
  /-- 有关监督检查活动。 -/
  isSupervisionInspectionActivity : FactStatus
  /-- 依法规范开展。 -/
  conductedAccordingToLawAndStandards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28LawfulAndStandardizedInspection :
    LegalModel (LawfulInspectionActivitiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 28 "1"
       "有关监督检查活动应当依法规范开展。"
     methods := [.literal]
     conclusion := "属于有关监督检查活动 ∧ 依法规范开展的，第28条第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第28条第二句的二要件：“依法规范开展”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有关监督检查活动，是否依法规范开展。"] },
   fun f => f.isSupervisionInspectionActivity.and f.conductedAccordingToLawAndStandards⟩

theorem art28_lawful_and_standardized_inspection_iff (f : LawfulInspectionActivitiesFacts) :
    art28LawfulAndStandardizedInspection.expected f = .established ↔
      (f.isSupervisionInspectionActivity = .established ∧
        f.conductedAccordingToLawAndStandards = .established) := by
  unfold art28LawfulAndStandardizedInspection
  simp only [FactStatus.and_eq_established_iff]

theorem art28_lawful_and_standardized_inspection_negated_iff
    (f : LawfulInspectionActivitiesFacts) :
    art28LawfulAndStandardizedInspection.expected f = .negated ↔
      (f.isSupervisionInspectionActivity = .negated ∨
        f.conductedAccordingToLawAndStandards = .negated) := by
  unfold art28LawfulAndStandardizedInspection
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_lawful_and_standardized_inspection_edges :
    art28LawfulAndStandardizedInspection.expected ⟨.established, .established⟩ = .established ∧
    art28LawfulAndStandardizedInspection.expected ⟨.negated, .established⟩ = .negated ∧
    art28LawfulAndStandardizedInspection.expected ⟨.established, .negated⟩ = .negated ∧
    art28LawfulAndStandardizedInspection.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28SupervisionInspection.reading.source.provision.article.base,
        art28SupervisionInspection.reading.source.provision.paragraph),
      (art28LawfulAndStandardizedInspection.reading.source.provision.article.base,
        art28LawfulAndStandardizedInspection.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(28, "1"), (28, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.SupervisionInspection

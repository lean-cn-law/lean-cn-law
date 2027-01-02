import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第二十条：涉案资金查询止付冻结解冻返还制度与配合义务

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第二十条：

国务院公安部门会同有关部门建立完善电信网络诈骗涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度，明确有关条件、程序和救济措施。

公安机关依法决定采取上述措施的，银行业金融机构、非银行支付机构应当予以配合。

本模块核验第20条的两组要件：
制度建立：国务院公安部门会同有关部门 ∧ 建立完善涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度 ∧ 明确有关条件、程序和救济措施 → 第20条第一款要求成立；
配合义务：公安机关依法决定采取上述措施 ∧ 银行业金融机构、非银行支付机构予以配合 → 第20条第二款要求成立。
“即时查询、紧急止付、快速冻结、及时解冻和资金返还制度”“有关条件、程序和救济措施”“依法决定”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.FundsFreeze

open CnLaw CnLaw.Organization

/-! ## 一、第20条第一款：涉案资金查询止付冻结解冻返还制度 -/

@[legal_model] structure FundsMeasuresSystemFacts where
  /-- 国务院公安部门会同有关部门。 -/
  stateCouncilPublicSecurityWithRelatedDepartments : FactStatus
  /-- 建立完善涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度。 -/
  establishesFundsMeasuresSystem : FactStatus
  /-- 明确有关条件、程序和救济措施。 -/
  clarifiesConditionsProceduresAndRemedies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20FundsMeasuresSystem :
    LegalModel (FundsMeasuresSystemFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 20 "1"
       "国务院公安部门会同有关部门建立完善电信网络诈骗涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度，明确有关条件、程序和救济措施。"
     methods := [.literal]
     conclusion := "国务院公安部门会同有关部门 ∧ 建立完善涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度 ∧ 明确有关条件、程序和救济措施的，第20条第一款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第20条第一款制度建立的三要件：“涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度”“条件、程序和救济措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国务院公安部门会同有关部门，是否建立完善涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度，是否明确有关条件、程序和救济措施。"] },
   fun f =>
     (f.stateCouncilPublicSecurityWithRelatedDepartments.and
        f.establishesFundsMeasuresSystem).and
       f.clarifiesConditionsProceduresAndRemedies⟩

theorem art20_funds_measures_system_iff (f : FundsMeasuresSystemFacts) :
    art20FundsMeasuresSystem.expected f = .established ↔
      (f.stateCouncilPublicSecurityWithRelatedDepartments = .established ∧
        f.establishesFundsMeasuresSystem = .established ∧
        f.clarifiesConditionsProceduresAndRemedies = .established) := by
  unfold art20FundsMeasuresSystem
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art20_funds_measures_system_negated_iff (f : FundsMeasuresSystemFacts) :
    art20FundsMeasuresSystem.expected f = .negated ↔
      (f.stateCouncilPublicSecurityWithRelatedDepartments = .negated ∨
        f.establishesFundsMeasuresSystem = .negated ∨
        f.clarifiesConditionsProceduresAndRemedies = .negated) := by
  unfold art20FundsMeasuresSystem
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art20_funds_measures_system_edges :
    art20FundsMeasuresSystem.expected ⟨.established, .established, .established⟩ = .established ∧
    art20FundsMeasuresSystem.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art20FundsMeasuresSystem.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art20FundsMeasuresSystem.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art20FundsMeasuresSystem.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第20条第二款：银行业金融机构、非银行支付机构配合义务 -/

@[legal_model] structure CooperationFacts where
  /-- 公安机关依法决定采取上述措施。 -/
  publicSecurityDecidesMeasuresAccordingToLaw : FactStatus
  /-- 银行业金融机构、非银行支付机构予以配合。 -/
  bankOrNonBankPaymentInstitutionCooperates : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20Cooperation :
    LegalModel (CooperationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 20 "2"
       "公安机关依法决定采取上述措施的，银行业金融机构、非银行支付机构应当予以配合。"
     methods := [.literal]
     conclusion := "公安机关依法决定采取上述措施 ∧ 银行业金融机构、非银行支付机构予以配合的，第20条第二款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第20条第二款配合义务的二要件：“依法决定采取上述措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["公安机关是否依法决定采取上述措施，银行业金融机构、非银行支付机构是否予以配合。"] },
   fun f =>
     f.publicSecurityDecidesMeasuresAccordingToLaw.and
       f.bankOrNonBankPaymentInstitutionCooperates⟩

theorem art20_cooperation_iff (f : CooperationFacts) :
    art20Cooperation.expected f = .established ↔
      (f.publicSecurityDecidesMeasuresAccordingToLaw = .established ∧
        f.bankOrNonBankPaymentInstitutionCooperates = .established) := by
  unfold art20Cooperation
  simp only [FactStatus.and_eq_established_iff]

theorem art20_cooperation_negated_iff (f : CooperationFacts) :
    art20Cooperation.expected f = .negated ↔
      (f.publicSecurityDecidesMeasuresAccordingToLaw = .negated ∨
        f.bankOrNonBankPaymentInstitutionCooperates = .negated) := by
  unfold art20Cooperation
  simp only [FactStatus.and_eq_negated_iff]

theorem art20_cooperation_edges :
    art20Cooperation.expected ⟨.established, .established⟩ = .established ∧
    art20Cooperation.expected ⟨.negated, .established⟩ = .negated ∧
    art20Cooperation.expected ⟨.established, .negated⟩ = .negated ∧
    art20Cooperation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art20FundsMeasuresSystem.reading.source.provision.article.base,
        art20FundsMeasuresSystem.reading.source.provision.paragraph),
      (art20Cooperation.reading.source.provision.article.base,
        art20Cooperation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(20, "1"), (20, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.FundsFreeze

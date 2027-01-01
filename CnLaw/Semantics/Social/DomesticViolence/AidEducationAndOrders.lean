import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反家庭暴力法》第十九条、第二十二条、第二十七条、第二十九条、第三十二条：法律援助、加害人教育、保护令条件措施与送达执行

《中华人民共和国反家庭暴力法》（`cn_06_023`，2015-12-27 通过，2016-03-01 施行）本批次覆盖：
- 第十九条：法律援助机构为家暴受害人提供法律援助；人民法院对家暴受害人缓收、减收或者免收诉讼费用（两款）；
- 第二十二条：工会、共青团、妇联、残联、居委会、村委会等对加害人法治教育；必要时对加害人、受害人心理辅导；
- 第二十七条：人身安全保护令三项条件（明确被申请人、具体请求、遭受家暴或面临现实危险）；
- 第二十九条：人身安全保护令四类措施（禁止家暴、禁止骚扰跟踪接触、责令迁出、其他保护人身安全措施）；
- 第三十二条：保护令送达申请人/被申请人/公安机关/居委会/村委会等，法院执行、公安机关及居委会村委会等协助执行。

本模块不认定立法缺陷；受害人、加害人、保护令条件、措施范围及送达执行具体事实由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.DomesticViolence.AidEducationAndOrders

open CnLaw CnLaw.Organization

@[legal_model] structure Art19Paragraph1Facts where
  isLegalAidInstitution : FactStatus
  isDomesticViolenceVictim : FactStatus
  providesLegalAidAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19Paragraph1 :
    LegalModel (Art19Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 19 "1"
       "法律援助机构应当依法为家庭暴力受害人提供法律援助。"
     methods := [.literal]
     conclusion := "法律援助机构对家庭暴力受害人，须依法提供法律援助；非机构或非受害人视为未触发。"
     scopeNote := "只核第19条第1款法律援助：法律援助机构身份、受害人身份及依法提供法援事实由外部事实或有权解释核定。"
     externalFacts := ["是否为法律援助机构", "是否为家庭暴力受害人", "是否依法提供法律援助"] },
   fun f =>
     (f.isLegalAidInstitution.and f.isDomesticViolenceVictim).not.or
       f.providesLegalAidAccordingToLaw⟩

theorem art19_paragraph1_iff (f : Art19Paragraph1Facts) :
    art19Paragraph1.expected f = .established ↔
      (f.isLegalAidInstitution = .negated ∨ f.isDomesticViolenceVictim = .negated ∨
        f.providesLegalAidAccordingToLaw = .established) := by
  unfold art19Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art19_paragraph1_negated_iff (f : Art19Paragraph1Facts) :
    art19Paragraph1.expected f = .negated ↔
      (f.isLegalAidInstitution = .established ∧ f.isDomesticViolenceVictim = .established ∧
        f.providesLegalAidAccordingToLaw = .negated) := by
  unfold art19Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art19_paragraph1_edges :
    art19Paragraph1.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art19Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art19Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art19Paragraph1.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art19Paragraph1.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art19Paragraph1.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art19Paragraph2Facts where
  isPeopleCourt : FactStatus
  isDomesticViolenceVictim : FactStatus
  defersReducesOrExemptsLitigationFeesAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19Paragraph2 :
    LegalModel (Art19Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 19 "2"
       "人民法院应当依法对家庭暴力受害人缓收、减收或者免收诉讼费用。"
     methods := [.literal]
     conclusion := "人民法院对家庭暴力受害人，须依法缓收、减收或者免收诉讼费用；非法院或非受害人视为未触发。"
     scopeNote := "只核第19条第2款诉讼费用缓减免：法院身份、受害人身份及依法缓减免事实由外部事实或有权解释核定；不判断具体减免种类与金额。"
     externalFacts := ["是否为人民法院", "是否为家庭暴力受害人", "是否依法缓收、减收或者免收诉讼费用"] },
   fun f =>
     (f.isPeopleCourt.and f.isDomesticViolenceVictim).not.or
       f.defersReducesOrExemptsLitigationFeesAccordingToLaw⟩

theorem art19_paragraph2_iff (f : Art19Paragraph2Facts) :
    art19Paragraph2.expected f = .established ↔
      (f.isPeopleCourt = .negated ∨ f.isDomesticViolenceVictim = .negated ∨
        f.defersReducesOrExemptsLitigationFeesAccordingToLaw = .established) := by
  unfold art19Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art19_paragraph2_negated_iff (f : Art19Paragraph2Facts) :
    art19Paragraph2.expected f = .negated ↔
      (f.isPeopleCourt = .established ∧ f.isDomesticViolenceVictim = .established ∧
        f.defersReducesOrExemptsLitigationFeesAccordingToLaw = .negated) := by
  unfold art19Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art19_paragraph2_edges :
    art19Paragraph2.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art19Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art19Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art19Paragraph2.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art19Paragraph2.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art19Paragraph2.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art22LegalEducationFacts where
  isListedOrganization : FactStatus
  personIsPerpetratorOfDomesticViolence : FactStatus
  legalEducationProvidedToPerpetrator : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22LegalEducation :
    LegalModel (Art22LegalEducationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 22 "1"
       "工会、共产主义青年团、妇女联合会、残疾人联合会、居民委员会、村民委员会等应当对实施家庭暴力的加害人进行法治教育，必要时可以对加害人、受害人进行心理辅导。"
     methods := [.literal]
     conclusion := "工会、共青团、妇联、残联、居委会、村委会等对实施家暴的加害人，须进行法治教育；非列举组织或非加害人视为未触发。"
     scopeNote := "只核第22条对加害人法治教育职责：组织范围及法治教育事实由外部事实或有权解释核定；心理辅导另由独立模型核验。"
     externalFacts := ["是否属于工会、共产主义青年团、妇女联合会、残疾人联合会、居民委员会、村民委员会等", "是否属于实施家庭暴力的加害人", "是否进行法治教育"] },
   fun f =>
     (f.isListedOrganization.and f.personIsPerpetratorOfDomesticViolence).not.or
       f.legalEducationProvidedToPerpetrator⟩

theorem art22_legal_education_iff (f : Art22LegalEducationFacts) :
    art22LegalEducation.expected f = .established ↔
      (f.isListedOrganization = .negated ∨ f.personIsPerpetratorOfDomesticViolence = .negated ∨
        f.legalEducationProvidedToPerpetrator = .established) := by
  unfold art22LegalEducation
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art22_legal_education_negated_iff (f : Art22LegalEducationFacts) :
    art22LegalEducation.expected f = .negated ↔
      (f.isListedOrganization = .established ∧ f.personIsPerpetratorOfDomesticViolence = .established ∧
        f.legalEducationProvidedToPerpetrator = .negated) := by
  unfold art22LegalEducation
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art22_legal_education_edges :
    art22LegalEducation.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art22LegalEducation.expected ⟨.established, .established, .established⟩ = .established ∧
    art22LegalEducation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art22LegalEducation.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art22LegalEducation.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art22LegalEducation.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art22CounselingFacts where
  isListedOrganization : FactStatus
  personIsPerpetratorOfDomesticViolence : FactStatus
  isDomesticViolenceVictim : FactStatus
  counselingIsNecessary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22Counseling :
    LegalModel (Art22CounselingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 22 "1"
       "工会、共产主义青年团、妇女联合会、残疾人联合会、居民委员会、村民委员会等应当对实施家庭暴力的加害人进行法治教育，必要时可以对加害人、受害人进行心理辅导。"
     methods := [.literal]
     conclusion := "本条所列组织等在必要时可以对加害人、受害人进行心理辅导。就同一拟受辅导人核验，两种身份任一成立即可满足对象条件。"
     scopeNote := "仅核第22条后半段的授权。授权成立不产生必须辅导的义务，授权不成立也不排除其他依据。组织范围、对象身份和必要性由外部核实。"
     externalFacts := ["组织是否属于第22条规定的范围", "拟受辅导人是否为实施家庭暴力的加害人", "该人是否为家庭暴力受害人", "对该人进行心理辅导是否必要"] },
   fun f =>
     f.isListedOrganization.and
       ((f.personIsPerpetratorOfDomesticViolence.or f.isDomesticViolenceVictim).and
         f.counselingIsNecessary)⟩

theorem art22_counseling_iff (f : Art22CounselingFacts) :
    art22Counseling.expected f = .established ↔
      (f.isListedOrganization = .established ∧
       (f.personIsPerpetratorOfDomesticViolence = .established ∨
        f.isDomesticViolenceVictim = .established) ∧
       f.counselingIsNecessary = .established) := by
  unfold art22Counseling
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art22_counseling_negated_iff (f : Art22CounselingFacts) :
    art22Counseling.expected f = .negated ↔
      (f.isListedOrganization = .negated ∨
       (f.personIsPerpetratorOfDomesticViolence = .negated ∧
        f.isDomesticViolenceVictim = .negated) ∨
       f.counselingIsNecessary = .negated) := by
  unfold art22Counseling
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art22_counseling_edges :
    art22Counseling.expected ⟨.established, .established, .negated, .established⟩ = .established ∧
    art22Counseling.expected ⟨.established, .negated, .established, .established⟩ = .established ∧
    art22Counseling.expected ⟨.established, .undetermined, .established, .established⟩ = .established ∧
    art22Counseling.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art22Counseling.expected ⟨.established, .negated, .undetermined, .established⟩ = .undetermined ∧
    art22Counseling.expected ⟨.established, .undetermined, .undetermined, .established⟩ = .undetermined ∧
    art22Counseling.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art22Counseling.expected ⟨.established, .negated, .established, .negated⟩ = .negated ∧
    art22Counseling.expected ⟨.undetermined, .established, .negated, .established⟩ = .undetermined ∧
    art22Counseling.expected ⟨.established, .negated, .established, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Art27Facts where
  hasClearRespondent : FactStatus
  hasSpecificRequest : FactStatus
  hasSufferedDomesticViolenceOrFacesRealDangerOfDomesticViolence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27 :
    LegalModel (Art27Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 27 "1"
       "作出人身安全保护令，应当具备下列条件：\n（一）有明确的被申请人；\n（二）有具体的请求；\n（三）有遭受家庭暴力或者面临家庭暴力现实危险的情形。"
     methods := [.literal]
     conclusion := "作出人身安全保护令须同时具备：明确被申请人 ∧ 具体请求 ∧ 遭受家暴或面临现实危险；任一项不成立则条件不成立。"
     scopeNote := "只核第27条三项条件：明确被申请人、具体请求及家暴/现实危险认定由外部事实或有权解释核定；不推定满足条件即必须签发。"
     externalFacts := ["是否有明确的被申请人", "是否有具体的请求", "是否遭受家庭暴力或者面临家庭暴力现实危险"] },
   fun f =>
     (f.hasClearRespondent.and f.hasSpecificRequest).and
       f.hasSufferedDomesticViolenceOrFacesRealDangerOfDomesticViolence⟩

theorem art27_iff (f : Art27Facts) :
    art27.expected f = .established ↔
      (f.hasClearRespondent = .established ∧ f.hasSpecificRequest = .established ∧
        f.hasSufferedDomesticViolenceOrFacesRealDangerOfDomesticViolence = .established) := by
  unfold art27
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art27_negated_iff (f : Art27Facts) :
    art27.expected f = .negated ↔
      (f.hasClearRespondent = .negated ∨ f.hasSpecificRequest = .negated ∨
        f.hasSufferedDomesticViolenceOrFacesRealDangerOfDomesticViolence = .negated) := by
  unfold art27
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art27_edges :
    art27.expected ⟨.established, .established, .established⟩ = .established ∧
    art27.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art27.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art27.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art27.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model, legal_non_action] inductive ProtectionOrderMeasure where
  | prohibitDomesticViolence
  | prohibitHarassmentStalkingContact
  | orderMoveOut
  | otherPersonalSafetyMeasure
  deriving DecidableEq, Repr

@[legal_model] def art29Measures : LegalModel (List ProtectionOrderMeasure) :=
  LegalModel.literal
    (.inEdition ⟨"cn_06_023", "2016-03-01"⟩ 29 "1"
      "人身安全保护令可以包括下列措施：\n（一）禁止被申请人实施家庭暴力；\n（二）禁止被申请人骚扰、跟踪、接触申请人及其相关近亲属；\n（三）责令被申请人迁出申请人住所；\n（四）保护申请人人身安全的其他措施。")
    "第29条规定人身安全保护令可以包括四类措施：禁止家暴、禁止骚扰跟踪接触、责令迁出住所及其他保护人身安全措施。"
    "仅刻画四类措施清单及授权边界；具体案件适用与第四类其他措施外延另行核定。"
    [.prohibitDomesticViolence, .prohibitHarassmentStalkingContact, .orderMoveOut,
     .otherPersonalSafetyMeasure]

@[legal_model] def art29MeasureTerms : LegalModel.EnumerationMapping art29Measures :=
  art29Measures.mapAtoms [
    ("禁止被申请人实施家庭暴力", .prohibitDomesticViolence),
    ("禁止被申请人骚扰、跟踪、接触申请人及其相关近亲属", .prohibitHarassmentStalkingContact),
    ("责令被申请人迁出申请人住所", .orderMoveOut),
    ("保护申请人人身安全的其他措施", .otherPersonalSafetyMeasure)
  ]

theorem art29_measures_article : art29Measures.reading.source.provision.article.base = 29 := rfl

@[legal_model] def art29 :
    LegalModel (FactStatus → FactStatus → ProtectionOrderMeasure → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 29 "1"
       "人身安全保护令可以包括下列措施：\n（一）禁止被申请人实施家庭暴力；\n（二）禁止被申请人骚扰、跟踪、接触申请人及其相关近亲属；\n（三）责令被申请人迁出申请人住所；\n（四）保护申请人人身安全的其他措施。"
     methods := [.literal]
     conclusion := "保护令作出时，可包含第29条列举四类措施；前三类依法定列举，第四类须保护申请人人身安全。未作出保护令则措施授权不成立。"
     scopeNote := "只核第29条保护令措施授权：.established 表示获授权可包含，不表示必须包含；第四类“其他措施”须外部核定是否保护申请人人身安全。"
     externalFacts := ["是否已作出人身安全保护令", "第四类其他措施是否保护申请人人身安全", "所查措施类型"] },
   fun orderMade otherSafety measure =>
     orderMade.and
       (match measure with
        | .otherPersonalSafetyMeasure => otherSafety
        | _ => .established)⟩

theorem art29_iff (orderMade otherSafety : FactStatus) (measure : ProtectionOrderMeasure) :
    art29.expected orderMade otherSafety measure = .established ↔
      (orderMade = .established ∧
        (match measure with
         | .otherPersonalSafetyMeasure => otherSafety = .established
         | _ => True)) := by
  cases measure <;> simp [art29, FactStatus.and_eq_established_iff]

theorem art29_negated_iff (orderMade otherSafety : FactStatus) (measure : ProtectionOrderMeasure) :
    art29.expected orderMade otherSafety measure = .negated ↔
      (orderMade = .negated ∨
        (measure = .otherPersonalSafetyMeasure ∧ otherSafety = .negated)) := by
  cases measure <;> simp [art29, FactStatus.and_eq_negated_iff]

theorem art29_edges :
    art29.expected .established .established .prohibitDomesticViolence = .established ∧
    art29.expected .established .negated .prohibitHarassmentStalkingContact = .established ∧
    art29.expected .negated .negated .orderMoveOut = .negated ∧
    art29.expected .established .negated .otherPersonalSafetyMeasure = .negated ∧
    art29.expected .established .established .otherPersonalSafetyMeasure = .established ∧
    art29.expected .undetermined .negated .otherPersonalSafetyMeasure = .negated ∧
    art29.expected .undetermined .established .otherPersonalSafetyMeasure = .undetermined := by
  decide

@[legal_model] structure Art32Facts where
  protectionOrderIsMade : FactStatus
  servedOnApplicantRespondentPublicSecurityAndRelevantOrganizations : FactStatus
  peopleCourtExecutes : FactStatus
  publicSecurityAndResidentsVillagersCommitteesAssistExecution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32 :
    LegalModel (Art32Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 32 "1"
       "人民法院作出人身安全保护令后，应当送达申请人、被申请人、公安机关以及居民委员会、村民委员会等有关组织。人身安全保护令由人民法院执行，公安机关以及居民委员会、村民委员会等应当协助执行。"
     methods := [.literal]
     conclusion := "保护令作出后，须送达申请人、被申请人、公安机关及居委会村委会等 ∧ 由人民法院执行 ∧ 公安机关及居委会村委会等协助执行；未作出视为未触发。"
     scopeNote := "只核第32条送达与执行分工：送达对象、执行与协助执行事实由外部事实或有权解释核定。"
     externalFacts := ["是否作出人身安全保护令", "是否送达申请人、被申请人、公安机关以及居民委员会、村民委员会等有关组织", "是否由人民法院执行", "公安机关以及居民委员会、村民委员会等是否协助执行"] },
   fun f =>
     f.protectionOrderIsMade.not.or
       ((f.servedOnApplicantRespondentPublicSecurityAndRelevantOrganizations.and
          f.peopleCourtExecutes).and
          f.publicSecurityAndResidentsVillagersCommitteesAssistExecution)⟩

theorem art32_iff (f : Art32Facts) :
    art32.expected f = .established ↔
      (f.protectionOrderIsMade = .negated ∨
        (f.servedOnApplicantRespondentPublicSecurityAndRelevantOrganizations = .established ∧
          f.peopleCourtExecutes = .established ∧
          f.publicSecurityAndResidentsVillagersCommitteesAssistExecution = .established)) := by
  unfold art32
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art32_negated_iff (f : Art32Facts) :
    art32.expected f = .negated ↔
      (f.protectionOrderIsMade = .established ∧
        (f.servedOnApplicantRespondentPublicSecurityAndRelevantOrganizations = .negated ∨
          f.peopleCourtExecutes = .negated ∨
          f.publicSecurityAndResidentsVillagersCommitteesAssistExecution = .negated)) := by
  unfold art32
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art32_edges :
    art32.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art32.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art32.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art32.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art32.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art32.expected ⟨.undetermined, .established, .established, .established⟩ = .established ∧
    art32.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号与措施枚举，防止条文错位。
example :
    [(art19Paragraph1.reading.source.provision.article.base, art19Paragraph1.reading.source.provision.paragraph),
     (art19Paragraph2.reading.source.provision.article.base, art19Paragraph2.reading.source.provision.paragraph),
     (art22LegalEducation.reading.source.provision.article.base, art22LegalEducation.reading.source.provision.paragraph),
     (art22Counseling.reading.source.provision.article.base, art22Counseling.reading.source.provision.paragraph),
     (art27.reading.source.provision.article.base, art27.reading.source.provision.paragraph),
     (art29.reading.source.provision.article.base, art29.reading.source.provision.paragraph),
     (art32.reading.source.provision.article.base, art32.reading.source.provision.paragraph)] =
      [(19, "1"), (19, "2"), (22, "1"), (22, "1"), (27, "1"), (29, "1"), (32, "1")] := rfl

end CnLaw.Semantics.Social.DomesticViolence.AidEducationAndOrders

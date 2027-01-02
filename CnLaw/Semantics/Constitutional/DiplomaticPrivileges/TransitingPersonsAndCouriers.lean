import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第二十二条：过境或逗留人员及第三国外交信使

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第二十二条：

下列人员享有在中国过境或者逗留期间所必需的豁免和不受侵犯：

（一）途经中国的外国驻第三国的外交代表和与其共同生活的配偶及未成年子女；

（二）持有中国外交签证或者持有外交护照（仅限互免签证的国家）来中国的外国官员；

（三）经中国政府同意给予本条所规定的特权与豁免的其他来中国访问的外国人士。

对途经中国的第三国外交信使及其所携带的外交邮袋，参照第十条、第十一条的规定办理。

本模块分款核验第22条：
- 第1款：属于第(一)至(三)项人员之一 → 享有在中国过境或者逗留期间所必需的豁免和不受侵犯。
- 第2款：途经中国的第三国外交信使及其所携带外交邮袋 ∧ 参照第10条、第11条规定办理 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TransitingPersonsAndCouriers

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", 22, "1"⟩
  quotation := "下列人员享有在中国过境或者逗留期间所必需的豁免和不受侵犯：\n（一）途经中国的外国驻第三国的外交代表和与其共同生活的配偶及未成年子女；\n（二）持有中国外交签证或者持有外交护照（仅限互免签证的国家）来中国的外国官员；\n（三）经中国政府同意给予本条所规定的特权与豁免的其他来中国访问的外国人士。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", 22, "2"⟩
  quotation := "对途经中国的第三国外交信使及其所携带的外交邮袋，参照第十条、第十一条的规定办理。"

@[legal_model] structure TransitingPersonsFacts where
  /-- 第(一)项：途经中国的外国驻第三国外交代表及共同生活的配偶和未成年子女。 -/
  transitingThirdStateDiplomatAndFamily : FactStatus
  /-- 第(二)项：持有中国外交签证或外交护照来中国的外国官员。 -/
  foreignOfficialWithDiplomaticVisaOrPassport : FactStatus
  /-- 第(三)项：经中国政府同意给予本条特权豁免的其他来中国访问的外国人士。 -/
  otherForeignVisitorApprovedByPRCGovernment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22TransitingPersons :
    LegalModel (TransitingPersonsFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "属于第(一)至(三)项人员之一的，享有在中国过境或者逗留期间所必需的豁免和不受侵犯，第22条第1款要求成立；三项均不属于的不成立。"
     scopeNote := "只核第22条第1款列举人员范围：各类人员身份及亲属关系的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于途经中国的外国驻第三国外交代表及配偶未成年子女、持有外交签证或护照来中国的外国官员、经中国政府同意的其他外国人士之一。"] },
   fun f =>
     ((f.transitingThirdStateDiplomatAndFamily.or
        f.foreignOfficialWithDiplomaticVisaOrPassport).or
        f.otherForeignVisitorApprovedByPRCGovernment)⟩

theorem art22_transiting_persons_iff (f : TransitingPersonsFacts) :
    art22TransitingPersons.expected f = .established ↔
      (f.transitingThirdStateDiplomatAndFamily = .established ∨
        f.foreignOfficialWithDiplomaticVisaOrPassport = .established ∨
        f.otherForeignVisitorApprovedByPRCGovernment = .established) := by
  unfold art22TransitingPersons
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art22_transiting_persons_negated_iff (f : TransitingPersonsFacts) :
    art22TransitingPersons.expected f = .negated ↔
      (f.transitingThirdStateDiplomatAndFamily = .negated ∧
        f.foreignOfficialWithDiplomaticVisaOrPassport = .negated ∧
        f.otherForeignVisitorApprovedByPRCGovernment = .negated) := by
  unfold art22TransitingPersons
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art22_transiting_persons_edges :
    art22TransitingPersons.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art22TransitingPersons.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art22TransitingPersons.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art22TransitingPersons.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art22TransitingPersons.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure ThirdStateCourierReferenceFacts where
  /-- 途经中国的第三国外交信使及其所携带的外交邮袋。 -/
  transitingThirdStateCourierWithDiplomaticBag : FactStatus
  /-- 参照第十条、第十一条规定办理。 -/
  handledByReferenceToArticles10And11 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22ThirdStateCourierReference :
    LegalModel (ThirdStateCourierReferenceFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "途经中国的第三国外交信使及其所携带外交邮袋 ∧ 参照第十条、第十一条规定办理的，第22条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第22条第2款两要件：第三国外交信使、外交邮袋及参照第10条、第11条办理的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为途经中国的第三国外交信使及其所携带的外交邮袋，是否参照第十条、第十一条规定办理。"] },
   fun f =>
     f.transitingThirdStateCourierWithDiplomaticBag.and
       f.handledByReferenceToArticles10And11⟩

theorem art22_third_state_courier_reference_iff (f : ThirdStateCourierReferenceFacts) :
    art22ThirdStateCourierReference.expected f = .established ↔
      (f.transitingThirdStateCourierWithDiplomaticBag = .established ∧
        f.handledByReferenceToArticles10And11 = .established) := by
  unfold art22ThirdStateCourierReference
  simp only [FactStatus.and_eq_established_iff]

theorem art22_third_state_courier_reference_negated_iff (f : ThirdStateCourierReferenceFacts) :
    art22ThirdStateCourierReference.expected f = .negated ↔
      (f.transitingThirdStateCourierWithDiplomaticBag = .negated ∨
        f.handledByReferenceToArticles10And11 = .negated) := by
  unfold art22ThirdStateCourierReference
  simp only [FactStatus.and_eq_negated_iff]

theorem art22_third_state_courier_reference_edges :
    art22ThirdStateCourierReference.expected ⟨.established, .established⟩ = .established ∧
    art22ThirdStateCourierReference.expected ⟨.negated, .established⟩ = .negated ∧
    art22ThirdStateCourierReference.expected ⟨.established, .negated⟩ = .negated ∧
    art22ThirdStateCourierReference.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art22TransitingPersons.reading.source.provision.article.base,
        art22TransitingPersons.reading.source.provision.paragraph),
     (art22ThirdStateCourierReference.reading.source.provision.article.base,
        art22ThirdStateCourierReference.reading.source.provision.paragraph)] =
      [(22, "1"), (22, "2")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TransitingPersonsAndCouriers

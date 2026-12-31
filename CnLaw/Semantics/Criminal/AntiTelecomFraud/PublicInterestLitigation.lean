import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第四十七条：人民检察院提起公益诉讼

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第四十七条：

人民检察院在履行反电信网络诈骗职责中，对于侵害国家利益和社会公共利益的行为，可以依法向人民法院提起公益诉讼。

本模块核验第47条：人民检察院 ∧ 在履行反电信网络诈骗职责中 ∧ 侵害国家利益和社会公共利益的行为 ∧ 可以依法向人民法院提起公益诉讼 → 第47条要求成立。
“人民检察院”“履行反电信网络诈骗职责中”“侵害国家利益和社会公共利益”“依法提起公益诉讼”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.PublicInterestLitigation

open CnLaw CnLaw.Organization

@[legal_model] structure PublicInterestLitigationFacts where
  /-- 人民检察院。 -/
  isPeopleProcuratorate : FactStatus
  /-- 在履行反电信网络诈骗职责中。 -/
  inPerformingAntiFraudDuties : FactStatus
  /-- 侵害国家利益和社会公共利益的行为。 -/
  harmsStateOrPublicInterest : FactStatus
  /-- 可以依法向人民法院提起公益诉讼。 -/
  mayFilePublicInterestLitigation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47PublicInterestLitigation :
    LegalModel (PublicInterestLitigationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 47 "1"
       "人民检察院在履行反电信网络诈骗职责中，对于侵害国家利益和社会公共利益的行为，可以依法向人民法院提起公益诉讼。"
     methods := [.literal]
     conclusion := "人民检察院 ∧ 在履行反电信网络诈骗职责中 ∧ 侵害国家利益和社会公共利益的行为 ∧ 可以依法提起公益诉讼的，第47条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第47条公益诉讼的四要件：“人民检察院”“履行反电信网络诈骗职责中”“侵害国家利益和社会公共利益”“依法提起公益诉讼”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否人民检察院，是否在履行反电信网络诈骗职责中，行为是否侵害国家利益和社会公共利益，是否可以依法向人民法院提起公益诉讼。"] },
   fun f =>
     ((f.isPeopleProcuratorate.and f.inPerformingAntiFraudDuties).and
        f.harmsStateOrPublicInterest).and f.mayFilePublicInterestLitigation⟩

theorem art47_public_interest_litigation_iff (f : PublicInterestLitigationFacts) :
    art47PublicInterestLitigation.expected f = .established ↔
      (f.isPeopleProcuratorate = .established ∧
        f.inPerformingAntiFraudDuties = .established ∧
        f.harmsStateOrPublicInterest = .established ∧
        f.mayFilePublicInterestLitigation = .established) := by
  unfold art47PublicInterestLitigation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art47_public_interest_litigation_negated_iff (f : PublicInterestLitigationFacts) :
    art47PublicInterestLitigation.expected f = .negated ↔
      (f.isPeopleProcuratorate = .negated ∨
        f.inPerformingAntiFraudDuties = .negated ∨
        f.harmsStateOrPublicInterest = .negated ∨
        f.mayFilePublicInterestLitigation = .negated) := by
  unfold art47PublicInterestLitigation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art47_public_interest_litigation_edges :
    art47PublicInterestLitigation.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art47PublicInterestLitigation.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art47PublicInterestLitigation.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art47PublicInterestLitigation.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art47PublicInterestLitigation.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art47PublicInterestLitigation.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art47PublicInterestLitigation.reading.source.provision.article.base,
        art47PublicInterestLitigation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(47, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.PublicInterestLitigation

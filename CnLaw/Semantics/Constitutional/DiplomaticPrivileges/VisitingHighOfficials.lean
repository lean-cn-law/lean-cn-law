import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第二十三条：来访外国国家元首、政府首脑、外交部长等

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第二十三条：

来中国访问的外国国家元首、政府首脑、外交部长及其他具有同等身份的官员，享有本条例所规定的特权与豁免。

本模块核验第23条：来中国访问的外国国家元首、政府首脑、外交部长或其他具有同等身份的官员 ∧ 享有本条例所规定的特权与豁免 → 第23条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.VisitingHighOfficials

open CnLaw CnLaw.Organization

@[legal_model] structure VisitingHighOfficialsFacts where
  /-- 来中国访问的外国国家元首、政府首脑、外交部长及其他具有同等身份的官员。 -/
  visitingHeadOfStateHeadOfGovernmentForeignMinisterOrEquivalent : FactStatus
  /-- 享有本条例所规定的特权与豁免。 -/
  enjoysPrivilegesAndImmunitiesUnderRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23VisitingHighOfficials :
    LegalModel (VisitingHighOfficialsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 23 "1"
       "来中国访问的外国国家元首、政府首脑、外交部长及其他具有同等身份的官员，享有本条例所规定的特权与豁免。"
     methods := [.literal]
     conclusion := "来中国访问的外国国家元首、政府首脑、外交部长或同等身份官员 ∧ 享有本条例规定特权与豁免的，第23条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第23条两要件：来访高级官员身份与特权豁免享有的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为来中国访问的外国国家元首、政府首脑、外交部长及其他具有同等身份的官员，是否享有本条例所规定的特权与豁免。"] },
   fun f =>
     f.visitingHeadOfStateHeadOfGovernmentForeignMinisterOrEquivalent.and
       f.enjoysPrivilegesAndImmunitiesUnderRegulations⟩

theorem art23_visiting_high_officials_iff (f : VisitingHighOfficialsFacts) :
    art23VisitingHighOfficials.expected f = .established ↔
      (f.visitingHeadOfStateHeadOfGovernmentForeignMinisterOrEquivalent = .established ∧
        f.enjoysPrivilegesAndImmunitiesUnderRegulations = .established) := by
  unfold art23VisitingHighOfficials
  simp only [FactStatus.and_eq_established_iff]

theorem art23_visiting_high_officials_negated_iff (f : VisitingHighOfficialsFacts) :
    art23VisitingHighOfficials.expected f = .negated ↔
      (f.visitingHeadOfStateHeadOfGovernmentForeignMinisterOrEquivalent = .negated ∨
        f.enjoysPrivilegesAndImmunitiesUnderRegulations = .negated) := by
  unfold art23VisitingHighOfficials
  simp only [FactStatus.and_eq_negated_iff]

theorem art23_visiting_high_officials_edges :
    art23VisitingHighOfficials.expected ⟨.established, .established⟩ = .established ∧
    art23VisitingHighOfficials.expected ⟨.negated, .established⟩ = .negated ∧
    art23VisitingHighOfficials.expected ⟨.established, .negated⟩ = .negated ∧
    art23VisitingHighOfficials.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art23VisitingHighOfficials.reading.source.provision.article.base,
        art23VisitingHighOfficials.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(23, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.VisitingHighOfficials

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第十八条：对红十字会公益事业的扶持

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第十八条：

国家对红十字会兴办的与其宗旨相符的公益事业给予扶持。

本模块核验第18条：红十字会兴办与其宗旨相符的公益事业 ∧ 国家给予扶持 → 第18条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.PublicWelfareSupport

open CnLaw CnLaw.Organization

@[legal_model] structure PublicWelfareSupportFacts where
  /-- 红十字会兴办与其宗旨相符的公益事业。 -/
  runsPublicWelfareUndertakingConsistentWithPurposes : FactStatus
  /-- 国家给予扶持。 -/
  stateGivesSupport : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18PublicWelfareSupport :
    LegalModel (PublicWelfareSupportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 18 "1"
       "国家对红十字会兴办的与其宗旨相符的公益事业给予扶持。"
     methods := [.literal]
     conclusion := "红十字会兴办与其宗旨相符的公益事业 ∧ 国家给予扶持的，第18条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第18条两要件：公益事业与宗旨相符性及国家扶持的认定由外部事实或有权解释核定。"
     externalFacts := ["红十字会是否兴办与其宗旨相符的公益事业，国家是否给予扶持。"] },
   fun f =>
     f.runsPublicWelfareUndertakingConsistentWithPurposes.and
       f.stateGivesSupport⟩

theorem art18_public_welfare_support_iff (f : PublicWelfareSupportFacts) :
    art18PublicWelfareSupport.expected f = .established ↔
      (f.runsPublicWelfareUndertakingConsistentWithPurposes = .established ∧
        f.stateGivesSupport = .established) := by
  unfold art18PublicWelfareSupport
  simp only [FactStatus.and_eq_established_iff]

theorem art18_public_welfare_support_negated_iff (f : PublicWelfareSupportFacts) :
    art18PublicWelfareSupport.expected f = .negated ↔
      (f.runsPublicWelfareUndertakingConsistentWithPurposes = .negated ∨
        f.stateGivesSupport = .negated) := by
  unfold art18PublicWelfareSupport
  simp only [FactStatus.and_eq_negated_iff]

theorem art18_public_welfare_support_edges :
    art18PublicWelfareSupport.expected ⟨.established, .established⟩ = .established ∧
    art18PublicWelfareSupport.expected ⟨.negated, .established⟩ = .negated ∧
    art18PublicWelfareSupport.expected ⟨.established, .negated⟩ = .negated ∧
    art18PublicWelfareSupport.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art18PublicWelfareSupport.reading.source.provision.article.base,
        art18PublicWelfareSupport.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(18, "1")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.PublicWelfareSupport

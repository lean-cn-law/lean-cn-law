import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第十五条：参与社区矫正工作的人员受法律保护

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第十五条：

社区矫正机构工作人员和其他参与社区矫正工作的人员依法开展社区矫正工作，受法律保护。

本模块核验第15条的两组要件：
受保护主体范围：社区矫正机构工作人员 ∨ 其他参与社区矫正工作的人员 → 属于第15条受法律保护的人员范围；
保护条件：属于该人员范围 ∧ 依法开展社区矫正工作 → 受法律保护。
“社区矫正机构工作人员”“其他参与社区矫正工作的人员”“依法开展社区矫正工作”的认定，不在本模型。

本模块不认定立法缺陷。上述概念与“受法律保护”具体内容的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.LegalProtection

open CnLaw CnLaw.Organization

/-! ## 一、第15条：受法律保护的人员范围 -/

@[legal_model] structure ProtectedPersonsFacts where
  /-- 社区矫正机构工作人员。 -/
  isCommunityCorrectionStaff : FactStatus
  /-- 其他参与社区矫正工作的人员。 -/
  isOtherParticipant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15ProtectedPersons :
    LegalModel (ProtectedPersonsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 15 "1"
       "社区矫正机构工作人员和其他参与社区矫正工作的人员依法开展社区矫正工作，受法律保护。"
     methods := [.literal]
     conclusion := "社区矫正机构工作人员 ∨ 其他参与社区矫正工作的人员的，属于第15条受法律保护的人员范围；两类均不成立的不属于。"
     scopeNote := "只核第15条“社区矫正机构工作人员和其他参与社区矫正工作的人员”的人员范围：“社区矫正机构工作人员”“其他参与社区矫正工作的人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否社区矫正机构工作人员，是否其他参与社区矫正工作的人员。"] },
   fun f => f.isCommunityCorrectionStaff.or f.isOtherParticipant⟩

theorem art15_protected_persons_iff (f : ProtectedPersonsFacts) :
    art15ProtectedPersons.expected f = .established ↔
      (f.isCommunityCorrectionStaff = .established ∨
        f.isOtherParticipant = .established) := by
  unfold art15ProtectedPersons
  simp only [FactStatus.or_eq_established_iff]

theorem art15_protected_persons_negated_iff (f : ProtectedPersonsFacts) :
    art15ProtectedPersons.expected f = .negated ↔
      (f.isCommunityCorrectionStaff = .negated ∧
        f.isOtherParticipant = .negated) := by
  unfold art15ProtectedPersons
  simp only [FactStatus.or_eq_negated_iff]

theorem art15_protected_persons_edges :
    art15ProtectedPersons.expected ⟨.established, .negated⟩ = .established ∧
    art15ProtectedPersons.expected ⟨.negated, .established⟩ = .established ∧
    art15ProtectedPersons.expected ⟨.negated, .negated⟩ = .negated ∧
    art15ProtectedPersons.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第15条：依法开展社区矫正工作受法律保护 -/

@[legal_model] structure LegalProtectionFacts where
  /-- 属于第15条规定的人员范围。 -/
  isPersonWithinScope : FactStatus
  /-- 依法开展社区矫正工作。 -/
  conductsWorkAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15LegalProtection :
    LegalModel (LegalProtectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 15 "1"
       "依法开展社区矫正工作，受法律保护。"
     methods := [.literal]
     conclusion := "属于第15条规定的人员范围 ∧ 依法开展社区矫正工作的，第15条受法律保护成立；二要件之一不成立的不成立。"
     scopeNote := "只核第15条“依法开展社区矫正工作，受法律保护”的二要件：“依法开展社区矫正工作”“受法律保护”的具体内容由外部事实或有权解释核定。"
     externalFacts := ["是否属于第15条规定的人员范围，是否依法开展社区矫正工作。"] },
   fun f => f.isPersonWithinScope.and f.conductsWorkAccordingToLaw⟩

theorem art15_legal_protection_iff (f : LegalProtectionFacts) :
    art15LegalProtection.expected f = .established ↔
      (f.isPersonWithinScope = .established ∧
        f.conductsWorkAccordingToLaw = .established) := by
  unfold art15LegalProtection
  simp only [FactStatus.and_eq_established_iff]

theorem art15_legal_protection_negated_iff (f : LegalProtectionFacts) :
    art15LegalProtection.expected f = .negated ↔
      (f.isPersonWithinScope = .negated ∨
        f.conductsWorkAccordingToLaw = .negated) := by
  unfold art15LegalProtection
  simp only [FactStatus.and_eq_negated_iff]

theorem art15_legal_protection_edges :
    art15LegalProtection.expected ⟨.established, .established⟩ = .established ∧
    art15LegalProtection.expected ⟨.negated, .established⟩ = .negated ∧
    art15LegalProtection.expected ⟨.established, .negated⟩ = .negated ∧
    art15LegalProtection.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art15ProtectedPersons.reading.source.provision.article.base,
        art15ProtectedPersons.reading.source.provision.paragraph),
      (art15LegalProtection.reading.source.provision.article.base,
        art15LegalProtection.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(15, "1"), (15, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.LegalProtection

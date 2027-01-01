import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第十三条：领事官员寓所、文书信件与财产不受侵犯

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第十三条：

领事官员的寓所不受侵犯。

领事官员的文书和信件不受侵犯。

领事官员的财产不受侵犯，但本条例第十四条另有规定的除外。

本模块分款核验第13条：
- 第1款：领事官员寓所不受侵犯 → 要求成立。
- 第2款：领事官员文书和信件不受侵犯 → 要求成立。
- 第3款：领事官员财产不受侵犯 ∧ 第14条未另有规定 → 要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.ResidenceDocumentsProperty

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 13, "1"⟩
  quotation := "领事官员的寓所不受侵犯。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 13, "2"⟩
  quotation := "领事官员的文书和信件不受侵犯。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_019", "1990-10-30", 13, "3"⟩
  quotation := "领事官员的财产不受侵犯，但本条例第十四条另有规定的除外。"

@[legal_model] structure ResidenceInviolabilityFacts where
  /-- 领事官员的寓所不受侵犯。 -/
  consularOfficerResidenceInviolable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13ResidenceInviolability :
    LegalModel (ResidenceInviolabilityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "领事官员寓所不受侵犯的，第13条第1款要求成立；否则不成立。"
     scopeNote := "只核第13条第1款：领事官员寓所范围及不受侵犯的认定由外部事实或有权解释核定。"
     externalFacts := ["领事官员的寓所是否不受侵犯。"] },
   fun f => f.consularOfficerResidenceInviolable⟩

theorem art13_residence_inviolability_iff (f : ResidenceInviolabilityFacts) :
    art13ResidenceInviolability.expected f = .established ↔
      f.consularOfficerResidenceInviolable = .established := by
  unfold art13ResidenceInviolability
  rfl

theorem art13_residence_inviolability_negated_iff (f : ResidenceInviolabilityFacts) :
    art13ResidenceInviolability.expected f = .negated ↔
      f.consularOfficerResidenceInviolable = .negated := by
  unfold art13ResidenceInviolability
  rfl

theorem art13_residence_inviolability_edges :
    art13ResidenceInviolability.expected ⟨.established⟩ = .established ∧
    art13ResidenceInviolability.expected ⟨.negated⟩ = .negated ∧
    art13ResidenceInviolability.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure DocumentsInviolabilityFacts where
  /-- 领事官员的文书和信件不受侵犯。 -/
  consularOfficerDocumentsAndCorrespondenceInviolable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13DocumentsInviolability :
    LegalModel (DocumentsInviolabilityFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "领事官员文书和信件不受侵犯的，第13条第2款要求成立；否则不成立。"
     scopeNote := "只核第13条第2款：文书和信件范围及不受侵犯的认定由外部事实或有权解释核定。"
     externalFacts := ["领事官员的文书和信件是否不受侵犯。"] },
   fun f => f.consularOfficerDocumentsAndCorrespondenceInviolable⟩

theorem art13_documents_inviolability_iff (f : DocumentsInviolabilityFacts) :
    art13DocumentsInviolability.expected f = .established ↔
      f.consularOfficerDocumentsAndCorrespondenceInviolable = .established := by
  unfold art13DocumentsInviolability
  rfl

theorem art13_documents_inviolability_negated_iff (f : DocumentsInviolabilityFacts) :
    art13DocumentsInviolability.expected f = .negated ↔
      f.consularOfficerDocumentsAndCorrespondenceInviolable = .negated := by
  unfold art13DocumentsInviolability
  rfl

theorem art13_documents_inviolability_edges :
    art13DocumentsInviolability.expected ⟨.established⟩ = .established ∧
    art13DocumentsInviolability.expected ⟨.negated⟩ = .negated ∧
    art13DocumentsInviolability.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure PropertyInviolabilityFacts where
  /-- 领事官员的财产不受侵犯。 -/
  consularOfficerPropertyInviolable : FactStatus
  /-- 本条例第14条另有规定。 -/
  article14ProvidesOtherwise : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13PropertyInviolability :
    LegalModel (PropertyInviolabilityFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "领事官员财产不受侵犯 ∧ 本条例第14条未另有规定的，第13条第3款要求成立；否则不成立。"
     scopeNote := "只核第13条第3款两要件：财产不受侵犯及第14条另有规定的认定由外部事实或有权解释核定。"
     externalFacts := ["领事官员的财产是否不受侵犯，本条例第14条是否另有规定。"] },
   fun f =>
     f.consularOfficerPropertyInviolable.and f.article14ProvidesOtherwise.not⟩

theorem art13_property_inviolability_iff (f : PropertyInviolabilityFacts) :
    art13PropertyInviolability.expected f = .established ↔
      (f.consularOfficerPropertyInviolable = .established ∧
        f.article14ProvidesOtherwise = .negated) := by
  unfold art13PropertyInviolability
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art13_property_inviolability_negated_iff (f : PropertyInviolabilityFacts) :
    art13PropertyInviolability.expected f = .negated ↔
      (f.consularOfficerPropertyInviolable = .negated ∨
        f.article14ProvidesOtherwise = .established) := by
  unfold art13PropertyInviolability
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art13_property_inviolability_edges :
    art13PropertyInviolability.expected ⟨.established, .negated⟩ = .established ∧
    art13PropertyInviolability.expected ⟨.established, .established⟩ = .negated ∧
    art13PropertyInviolability.expected ⟨.negated, .negated⟩ = .negated ∧
    art13PropertyInviolability.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art13ResidenceInviolability.reading.source.provision.article.base,
        art13ResidenceInviolability.reading.source.provision.paragraph),
     (art13DocumentsInviolability.reading.source.provision.article.base,
        art13DocumentsInviolability.reading.source.provision.paragraph),
     (art13PropertyInviolability.reading.source.provision.article.base,
        art13PropertyInviolability.reading.source.provision.paragraph)] =
      [(13, "1"), (13, "2"), (13, "3")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.ResidenceDocumentsProperty

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第十二条：临床用血包装、储存、运输的卫生标准

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第十二条：

临床用血的包装、储存、运输，必须符合国家规定的卫生标准和要求。

本模块核验第12条：包装 ∧ 储存 ∧ 运输均符合国家规定的卫生标准和要求 → 第12条要求成立。
上述标准与要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.ClinicalBloodHygieneStandards

open CnLaw CnLaw.Organization

@[legal_model] structure ClinicalBloodHygieneFacts where
  /-- 临床用血包装符合国家规定的卫生标准和要求。 -/
  packagingMeetsStateHygieneStandards : FactStatus
  /-- 临床用血储存符合国家规定的卫生标准和要求。 -/
  storageMeetsStateHygieneStandards : FactStatus
  /-- 临床用血运输符合国家规定的卫生标准和要求。 -/
  transportationMeetsStateHygieneStandards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12ClinicalBloodHygieneStandards :
    LegalModel (ClinicalBloodHygieneFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 12 "1"
       "临床用血的包装、储存、运输，必须符合国家规定的卫生标准和要求。"
     methods := [.literal]
     conclusion := "临床用血的包装 ∧ 储存 ∧ 运输均符合国家规定的卫生标准和要求的，第12条要求成立；三环节之一不成立的不成立。"
     scopeNote := "只核第12条三环节：包装、储存、运输是否符合国家卫生标准与要求的认定由外部事实或有权解释核定。"
     externalFacts := ["临床用血的包装、储存、运输是否分别符合国家规定的卫生标准和要求。"] },
   fun f =>
     (f.packagingMeetsStateHygieneStandards.and
        f.storageMeetsStateHygieneStandards).and
        f.transportationMeetsStateHygieneStandards⟩

theorem art12_clinical_blood_hygiene_standards_iff (f : ClinicalBloodHygieneFacts) :
    art12ClinicalBloodHygieneStandards.expected f = .established ↔
      (f.packagingMeetsStateHygieneStandards = .established ∧
        f.storageMeetsStateHygieneStandards = .established ∧
        f.transportationMeetsStateHygieneStandards = .established) := by
  unfold art12ClinicalBloodHygieneStandards
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art12_clinical_blood_hygiene_standards_negated_iff (f : ClinicalBloodHygieneFacts) :
    art12ClinicalBloodHygieneStandards.expected f = .negated ↔
      (f.packagingMeetsStateHygieneStandards = .negated ∨
        f.storageMeetsStateHygieneStandards = .negated ∨
        f.transportationMeetsStateHygieneStandards = .negated) := by
  unfold art12ClinicalBloodHygieneStandards
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art12_clinical_blood_hygiene_standards_edges :
    art12ClinicalBloodHygieneStandards.expected ⟨.established, .established, .established⟩ = .established ∧
    art12ClinicalBloodHygieneStandards.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art12ClinicalBloodHygieneStandards.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art12ClinicalBloodHygieneStandards.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art12ClinicalBloodHygieneStandards.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art12ClinicalBloodHygieneStandards.reading.source.provision.article.base,
        art12ClinicalBloodHygieneStandards.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(12, "1")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.ClinicalBloodHygieneStandards

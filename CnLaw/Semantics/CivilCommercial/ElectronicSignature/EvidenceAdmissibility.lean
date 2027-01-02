import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第七条：数据电文不得仅因电子形式被拒绝作为证据

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正）第七条：

数据电文不得仅因为其是以电子、光学、磁或者类似手段生成、发送、接收或者储存的而被拒绝作为证据使用。

本模块核验第7条：数据电文以电子光学磁或者类似手段生成发送接收储存 → 不得仅因此被拒绝作为证据使用（条件式）。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.EvidenceAdmissibility

open CnLaw CnLaw.Organization

@[legal_model] structure EvidenceAdmissibilityFacts where
  /-- 数据电文以电子、光学、磁或者类似手段生成、发送、接收或者储存。 -/
  producedByElectronicOpticalMagneticOrSimilarMeans : FactStatus
  /-- 不因其以该等手段生成发送接收储存而被拒绝作为证据使用。 -/
  notRejectedAsEvidenceSolelyForElectronicMeans : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7EvidenceAdmissibility :
    LegalModel (EvidenceAdmissibilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 7 "1"
       "数据电文不得仅因为其是以电子、光学、磁或者类似手段生成、发送、接收或者储存的而被拒绝作为证据使用。"
     methods := [.literal]
     conclusion := "数据电文非以电子光学磁或类似手段生成发送接收储存 ∨ 不因其电子手段而被拒绝作为证据使用的，第7条要求成立；以该等手段生成发送接收储存而被仅因此拒绝作为证据的不成立。"
     scopeNote := "只核第7条条件式：电子光学磁或类似手段生成发送接收储存及仅因此拒绝作为证据的认定由外部事实或有权解释核定。"
     externalFacts := ["数据电文是否以电子、光学、磁或者类似手段生成、发送、接收或者储存", "是否因其以电子、光学、磁或者类似手段生成、发送、接收或者储存而被拒绝作为证据使用"] },
   fun f =>
     f.producedByElectronicOpticalMagneticOrSimilarMeans.not.or
       f.notRejectedAsEvidenceSolelyForElectronicMeans⟩

theorem art7_evidence_admissibility_iff (f : EvidenceAdmissibilityFacts) :
    art7EvidenceAdmissibility.expected f = .established ↔
      (f.producedByElectronicOpticalMagneticOrSimilarMeans = .negated ∨
        f.notRejectedAsEvidenceSolelyForElectronicMeans = .established) := by
  unfold art7EvidenceAdmissibility
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art7_evidence_admissibility_negated_iff (f : EvidenceAdmissibilityFacts) :
    art7EvidenceAdmissibility.expected f = .negated ↔
      (f.producedByElectronicOpticalMagneticOrSimilarMeans = .established ∧
        f.notRejectedAsEvidenceSolelyForElectronicMeans = .negated) := by
  unfold art7EvidenceAdmissibility
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art7_evidence_admissibility_edges :
    art7EvidenceAdmissibility.expected ⟨.negated, .negated⟩ = .established ∧
    art7EvidenceAdmissibility.expected ⟨.established, .established⟩ = .established ∧
    art7EvidenceAdmissibility.expected ⟨.established, .negated⟩ = .negated ∧
    art7EvidenceAdmissibility.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7EvidenceAdmissibility.reading.source.provision.article.base,
        art7EvidenceAdmissibility.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(7, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.EvidenceAdmissibility

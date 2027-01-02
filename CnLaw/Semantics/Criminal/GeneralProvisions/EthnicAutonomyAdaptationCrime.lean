import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第九十条：民族自治地方的变通或者补充规定

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第九十条：

民族自治地方不能全部适用本法规定的，可以由自治区或者省的人民代表大会根据当地民族的政治、经济、文化的特点和本法规定的基本原则，制定变通或者补充的规定，报请全国人民代表大会常务委员会批准施行。

本模块核验第90条制定变通或者补充规定的三项要件：民族自治地方不能全部适用本法规定 ∧ 由自治区或者省的人民代表大会根据当地民族的政治、经济、文化的特点和本法规定的基本原则制定变通或者补充的规定 ∧ 报请全国人民代表大会常务委员会批准施行。
“不能全部适用”“当地民族的政治、经济、文化特点”“基本原则”的认定与本法的批准施行程序不在本模型。

本模块不认定立法缺陷。“民族自治地方不能全部适用本法规定”“自治区或者省的人民代表大会”“当地民族的政治、经济、文化的特点”
“变通或者补充的规定”“批准施行”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalEthnicAutonomyAdaptation

open CnLaw CnLaw.Organization

/-! ## 第90条：民族自治地方变通或者补充规定的要件 -/

@[legal_model] structure EthnicAutonomyAdaptationFacts where
  /-- 民族自治地方不能全部适用本法规定。 -/
  cannotFullyApplyThisLaw : FactStatus
  /-- 由自治区或者省的人民代表大会根据当地民族的政治、经济、文化的特点和本法规定的基本原则，制定变通或者补充的规定。 -/
  enactsAdaptationOrSupplement : FactStatus
  /-- 报请全国人民代表大会常务委员会批准施行。 -/
  approvedByNpcStandingCommittee : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art90Adaptation :
    LegalModel (EthnicAutonomyAdaptationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 90 "1"
       "民族自治地方不能全部适用本法规定的，可以由自治区或者省的人民代表大会根据当地民族的政治、经济、文化的特点和本法规定的基本原则，制定变通或者补充的规定，报请全国人民代表大会常务委员会批准施行。"
     methods := [.literal]
     conclusion := "民族自治地方不能全部适用本法规定 ∧ 由自治区或者省的人民代表大会制定变通或者补充的规定 ∧ 报请全国人民代表大会常务委员会批准施行的，第90条变通或者补充规定施行；三要件之一不成立的不成立。"
     scopeNote := "只核第90条变通或者补充规定的三项要件：“不能全部适用本法规定”“自治区或者省的人民代表大会制定变通或者补充的规定”“报请全国人民代表大会常务委员会批准施行”的认定由外部事实或有权解释核定。"
     externalFacts := ["民族自治地方是否不能全部适用本法规定，是否由自治区或者省的人民代表大会制定变通或者补充的规定，是否报请全国人民代表大会常务委员会批准。"] },
   fun f =>
     (f.cannotFullyApplyThisLaw.and f.enactsAdaptationOrSupplement).and
       f.approvedByNpcStandingCommittee⟩

theorem art90_adaptation_iff (f : EthnicAutonomyAdaptationFacts) :
    art90Adaptation.expected f = .established ↔
      (f.cannotFullyApplyThisLaw = .established ∧
        f.enactsAdaptationOrSupplement = .established ∧
        f.approvedByNpcStandingCommittee = .established) := by
  unfold art90Adaptation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art90_adaptation_negated_iff (f : EthnicAutonomyAdaptationFacts) :
    art90Adaptation.expected f = .negated ↔
      (f.cannotFullyApplyThisLaw = .negated ∨
        f.enactsAdaptationOrSupplement = .negated ∨
        f.approvedByNpcStandingCommittee = .negated) := by
  unfold art90Adaptation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art90_adaptation_edges :
    art90Adaptation.expected ⟨.established, .established, .established⟩ = .established ∧
    art90Adaptation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art90Adaptation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art90Adaptation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art90Adaptation.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art90Adaptation.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art90Adaptation.reading.source.provision.article.base,
        art90Adaptation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(90, "1")] := rfl

end CnLaw.Semantics.CriminalEthnicAutonomyAdaptation

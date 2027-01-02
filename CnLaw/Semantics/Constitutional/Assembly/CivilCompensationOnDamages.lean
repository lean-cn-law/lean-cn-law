import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第三十二条：破坏财物或侵害他人身体的赔偿责任

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第三十二条：

在举行集会、游行、示威过程中，破坏公私财物或者侵害他人身体造成伤亡的，除依照刑法或者治安管理处罚法的有关规定可以予以处罚外，还应当依法承担赔偿责任。

本模块核验第32条：在举行集会、游行、示威过程中 ∧ 破坏公私财物或者侵害他人身体造成伤亡 ∧ 依法承担赔偿责任 → 第32条要求成立。
刑法或者治安管理处罚法的处罚另依相关法律处理，本模型只核民事赔偿责任。
上述概念的认定，均由外部事实或有权解释核定。

本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.CivilCompensationOnDamages

open CnLaw CnLaw.Organization

@[legal_model] structure CivilCompensationFacts where
  /-- 在举行集会、游行、示威过程中。 -/
  duringAssemblyProcessionDemonstration : FactStatus
  /-- 破坏公私财物或者侵害他人身体造成伤亡。 -/
  damagesPropertyOrInjuresOthersCausingCasualties : FactStatus
  /-- 依法承担赔偿责任。 -/
  bearsCompensationLiabilityPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32CivilCompensation :
    LegalModel (CivilCompensationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_015", "2009-08-27"⟩ 32 "1"
       "在举行集会、游行、示威过程中，破坏公私财物或者侵害他人身体造成伤亡的，除依照刑法或者治安管理处罚法的有关规定可以予以处罚外，还应当依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "在举行集会、游行、示威过程中 ∧ 破坏公私财物或者侵害他人身体造成伤亡 ∧ 依法承担赔偿责任的，第32条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第32条民事赔偿责任三要件：破坏财物或侵害身体的认定由外部事实或有权解释核定；依刑法或治安管理处罚法的处罚另依相关法律处理。"
     externalFacts := ["是否在举行集会、游行、示威过程中，是否破坏公私财物或者侵害他人身体造成伤亡，是否依法承担赔偿责任。"] },
   fun f =>
     (f.duringAssemblyProcessionDemonstration.and
        f.damagesPropertyOrInjuresOthersCausingCasualties).and
        f.bearsCompensationLiabilityPerLaw⟩

theorem art32_civil_compensation_iff (f : CivilCompensationFacts) :
    art32CivilCompensation.expected f = .established ↔
      (f.duringAssemblyProcessionDemonstration = .established ∧
        f.damagesPropertyOrInjuresOthersCausingCasualties = .established ∧
        f.bearsCompensationLiabilityPerLaw = .established) := by
  unfold art32CivilCompensation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art32_civil_compensation_negated_iff (f : CivilCompensationFacts) :
    art32CivilCompensation.expected f = .negated ↔
      (f.duringAssemblyProcessionDemonstration = .negated ∨
        f.damagesPropertyOrInjuresOthersCausingCasualties = .negated ∨
        f.bearsCompensationLiabilityPerLaw = .negated) := by
  unfold art32CivilCompensation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art32_civil_compensation_edges :
    art32CivilCompensation.expected ⟨.established, .established, .established⟩ = .established ∧
    art32CivilCompensation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art32CivilCompensation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art32CivilCompensation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art32CivilCompensation.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art32CivilCompensation.reading.source.provision.article.base,
        art32CivilCompensation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(32, "1")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.CivilCompensationOnDamages

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第三十五条：造成污染、水土流失的从重处罚

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第三十五条：

造成黑土地污染、水土流失的，分别依照污染防治、水土保持等有关法律法规的规定从重处罚。

本模块采用强克莱尼条件规范模型核验第35条两项分别从重处罚：造成黑土地污染的，依照污染防治等有关法律法规规定从重处罚；造成水土流失的，依照水土保持等有关法律法规规定从重处罚。
本模块不认定立法缺陷；污染、水土流失、从重处罚及适用法律法规，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.AggravatedPenalties

open CnLaw CnLaw.Organization

@[legal_model] structure Art35Facts where
  /-- 造成黑土地污染。 -/
  causesBlackSoilPollution : FactStatus
  /-- 依照污染防治等有关法律法规的规定从重处罚。 -/
  punishedMoreSeverelyForPollutionAccordingToRelevantLawsAndRegulations : FactStatus
  /-- 造成水土流失。 -/
  causesSoilErosion : FactStatus
  /-- 依照水土保持等有关法律法规的规定从重处罚。 -/
  punishedMoreSeverelyForSoilErosionAccordingToRelevantLawsAndRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35 :
    LegalModel (Art35Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 35 "1"
       "造成黑土地污染、水土流失的，分别依照污染防治、水土保持等有关法律法规的规定从重处罚。"
     methods := [.literal]
     conclusion := "造成黑土地污染的按污染防治等法规从重处罚 ∧ 造成水土流失的按水土保持等法规从重处罚 两项条件规范均成立的，第35条要求成立。"
     scopeNote := "只核第35条两类违法后果分别从重处罚：黑土地污染、水土流失及所适用污染防治、水土保持等法律法规的认定由外部事实或有权解释核定；“等法律法规”为不穷尽列举。"
     externalFacts := ["是否造成黑土地污染", "造成黑土地污染是否依照污染防治等有关法律法规规定从重处罚", "是否造成水土流失", "造成水土流失是否依照水土保持等有关法律法规规定从重处罚"] },
   fun f =>
     (f.causesBlackSoilPollution.not.or
        f.punishedMoreSeverelyForPollutionAccordingToRelevantLawsAndRegulations).and
        (f.causesSoilErosion.not.or
          f.punishedMoreSeverelyForSoilErosionAccordingToRelevantLawsAndRegulations)⟩

theorem art35_iff (f : Art35Facts) :
    art35.expected f = .established ↔
      ((f.causesBlackSoilPollution = .negated ∨
          f.punishedMoreSeverelyForPollutionAccordingToRelevantLawsAndRegulations = .established) ∧
        (f.causesSoilErosion = .negated ∨
          f.punishedMoreSeverelyForSoilErosionAccordingToRelevantLawsAndRegulations = .established)) := by
  unfold art35
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem art35_negated_iff (f : Art35Facts) :
    art35.expected f = .negated ↔
      ((f.causesBlackSoilPollution = .established ∧
          f.punishedMoreSeverelyForPollutionAccordingToRelevantLawsAndRegulations = .negated) ∨
        (f.causesSoilErosion = .established ∧
          f.punishedMoreSeverelyForSoilErosionAccordingToRelevantLawsAndRegulations = .negated)) := by
  unfold art35
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem art35_edges :
    art35.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art35.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art35.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art35.expected ⟨.negated, .negated, .established, .negated⟩ = .negated ∧
    art35.expected ⟨.undetermined, .established, .negated, .negated⟩ = .established ∧
    art35.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art35.reading.source.provision.article.base,
      art35.reading.source.provision.paragraph) = (35, "1") := rfl

end CnLaw.Semantics.BlackSoil.AggravatedPenalties

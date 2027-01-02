import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第十六条：涉外国家民事案件程序的法律适用补充

现行《中华人民共和国外国国家豁免法》（`cn_02_052`，2023-09-01 通过，2024-01-01 施行）第十六条：

对于外国国家及其财产民事案件的审判和执行程序，本法没有规定的，适用中华人民共和国的民事诉讼法律以及其他相关法律的规定。

本模块核验第16条：外国国家及其财产民事案件的审判和执行程序 ∧ 本法没有规定 ∧ 适用中国民事诉讼法律以及其他相关法律 → 第16条要求成立。
程序事项与法律适用的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback

open CnLaw CnLaw.Organization

@[legal_model] structure ProceduralFallbackFacts where
  /-- 对外国国家及其财产民事案件的审判和执行程序。 -/
  trialAndEnforcementProceedingConcerningForeignStateOrProperty : FactStatus
  /-- 本法没有规定。 -/
  thisLawHasNoProvision : FactStatus
  /-- 适用中华人民共和国民事诉讼法律以及其他相关法律的规定。 -/
  appliesPRCCivilProcedureLawAndOtherRelevantLaws : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16ProceduralFallback :
    LegalModel (ProceduralFallbackFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2023-09-01"⟩ 16 "1"
       "对于外国国家及其财产民事案件的审判和执行程序，本法没有规定的，适用中华人民共和国的民事诉讼法律以及其他相关法律的规定。"
     methods := [.literal]
     conclusion := "涉外国家及其财产民事案件审执程序 ∧ 本法没有规定 ∧ 适用中国民事诉讼法律及其他相关法律的，第16条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第16条三要件：涉外审执程序、本法无规定与补充适用的认定由外部事实或有权解释核定。"
     externalFacts := ["是否外国国家及其财产民事案件的审判和执行程序，是否本法没有规定，是否适用中华人民共和国民事诉讼法律以及其他相关法律的规定。"] },
   fun f =>
     (f.trialAndEnforcementProceedingConcerningForeignStateOrProperty.and
        f.thisLawHasNoProvision).and
        f.appliesPRCCivilProcedureLawAndOtherRelevantLaws⟩

theorem art16_procedural_fallback_iff (f : ProceduralFallbackFacts) :
    art16ProceduralFallback.expected f = .established ↔
      (f.trialAndEnforcementProceedingConcerningForeignStateOrProperty = .established ∧
        f.thisLawHasNoProvision = .established ∧
        f.appliesPRCCivilProcedureLawAndOtherRelevantLaws = .established) := by
  unfold art16ProceduralFallback
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art16_procedural_fallback_negated_iff (f : ProceduralFallbackFacts) :
    art16ProceduralFallback.expected f = .negated ↔
      (f.trialAndEnforcementProceedingConcerningForeignStateOrProperty = .negated ∨
        f.thisLawHasNoProvision = .negated ∨
        f.appliesPRCCivilProcedureLawAndOtherRelevantLaws = .negated) := by
  unfold art16ProceduralFallback
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art16_procedural_fallback_edges :
    art16ProceduralFallback.expected ⟨.established, .established, .established⟩ = .established ∧
    art16ProceduralFallback.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art16ProceduralFallback.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art16ProceduralFallback.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art16ProceduralFallback.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art16ProceduralFallback.reading.source.provision.article.base,
        art16ProceduralFallback.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(16, "1")] := rfl

end CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第三条：保存与保护措施

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第三条：

国家对非物质文化遗产采取认定、记录、建档等措施予以保存，对体现中华民族优秀传统文化，具有历史、文学、艺术、科学价值的非物质文化遗产采取传承、传播等措施予以保护。

本模块分句核验第3条：
- 保存：国家采取认定、记录、建档等措施 ∧ 予以保存 → 保存要求成立。
- 保护：体现中华民族优秀传统文化 ∧ 具有历史、文学、艺术、科学价值 ∧ 采取传承、传播等措施予以保护 → 保护要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.PreservationAndProtectionMeasures

open CnLaw CnLaw.Organization

@[legal_source] def articleText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 3, "1"⟩
  quotation := "国家对非物质文化遗产采取认定、记录、建档等措施予以保存，对体现中华民族优秀传统文化，具有历史、文学、艺术、科学价值的非物质文化遗产采取传承、传播等措施予以保护。"

@[legal_model] structure PreservationMeasuresFacts where
  /-- 国家采取认定、记录、建档等措施。 -/
  adoptsIdentificationRecordingAndArchivingMeasures : FactStatus
  /-- 对非物质文化遗产予以保存。 -/
  preservesIntangibleCulturalHeritage : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3PreservationMeasures :
    LegalModel (PreservationMeasuresFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "国家采取认定、记录、建档等措施 ∧ 对非物质文化遗产予以保存的，第3条保存要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第3条保存要求两要件：认定记录建档措施与保存行为的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否采取认定、记录、建档等措施，是否对非物质文化遗产予以保存。"] },
   fun f =>
     f.adoptsIdentificationRecordingAndArchivingMeasures.and
       f.preservesIntangibleCulturalHeritage⟩

theorem art3_preservation_measures_iff (f : PreservationMeasuresFacts) :
    art3PreservationMeasures.expected f = .established ↔
      (f.adoptsIdentificationRecordingAndArchivingMeasures = .established ∧
        f.preservesIntangibleCulturalHeritage = .established) := by
  unfold art3PreservationMeasures
  simp only [FactStatus.and_eq_established_iff]

theorem art3_preservation_measures_negated_iff (f : PreservationMeasuresFacts) :
    art3PreservationMeasures.expected f = .negated ↔
      (f.adoptsIdentificationRecordingAndArchivingMeasures = .negated ∨
        f.preservesIntangibleCulturalHeritage = .negated) := by
  unfold art3PreservationMeasures
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_preservation_measures_edges :
    art3PreservationMeasures.expected ⟨.established, .established⟩ = .established ∧
    art3PreservationMeasures.expected ⟨.negated, .established⟩ = .negated ∧
    art3PreservationMeasures.expected ⟨.established, .negated⟩ = .negated ∧
    art3PreservationMeasures.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ProtectionMeasuresFacts where
  /-- 体现中华民族优秀传统文化。 -/
  reflectsFineTraditionalCulture : FactStatus
  /-- 具有历史、文学、艺术、科学价值。 -/
  hasHistoricalLiteraryArtisticOrScientificValue : FactStatus
  /-- 采取传承、传播等措施予以保护。 -/
  adoptsTransmissionOrDisseminationMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3ProtectionMeasures :
    LegalModel (ProtectionMeasuresFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "体现中华民族优秀传统文化 ∧ 具有历史、文学、艺术、科学价值 ∧ 采取传承、传播等措施予以保护的，第3条保护要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第3条保护要求三要件：优秀传统文化体现、历史文学艺术科学价值及传承传播措施的认定由外部事实或有权解释核定。"
     externalFacts := ["是否体现中华民族优秀传统文化，是否具有历史、文学、艺术、科学价值，是否采取传承、传播等措施予以保护。"] },
   fun f =>
     (f.reflectsFineTraditionalCulture.and
        f.hasHistoricalLiteraryArtisticOrScientificValue).and
        f.adoptsTransmissionOrDisseminationMeasures⟩

theorem art3_protection_measures_iff (f : ProtectionMeasuresFacts) :
    art3ProtectionMeasures.expected f = .established ↔
      (f.reflectsFineTraditionalCulture = .established ∧
        f.hasHistoricalLiteraryArtisticOrScientificValue = .established ∧
        f.adoptsTransmissionOrDisseminationMeasures = .established) := by
  unfold art3ProtectionMeasures
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_protection_measures_negated_iff (f : ProtectionMeasuresFacts) :
    art3ProtectionMeasures.expected f = .negated ↔
      (f.reflectsFineTraditionalCulture = .negated ∨
        f.hasHistoricalLiteraryArtisticOrScientificValue = .negated ∨
        f.adoptsTransmissionOrDisseminationMeasures = .negated) := by
  unfold art3ProtectionMeasures
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_protection_measures_edges :
    art3ProtectionMeasures.expected ⟨.established, .established, .established⟩ = .established ∧
    art3ProtectionMeasures.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art3ProtectionMeasures.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art3ProtectionMeasures.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art3ProtectionMeasures.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3PreservationMeasures.reading.source.provision.article.base,
        art3PreservationMeasures.reading.source.provision.paragraph),
     (art3ProtectionMeasures.reading.source.provision.article.base,
        art3ProtectionMeasures.reading.source.provision.paragraph)] =
      [(3, "1"), (3, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.PreservationAndProtectionMeasures

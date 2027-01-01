import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第十八条：农业投入品包装物与废弃物的回收利用

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第十八条分两款：

第一款：农业投入品生产者、经营者和使用者应当依法对农药、肥料、农用薄膜等农业投入品的包装物、废弃物进行回收以及资源化利用或者无害化处理，不得随意丢弃，防止黑土地污染。

第二款：县级人民政府应当采取措施，支持农药、肥料、农用薄膜等农业投入品包装物、废弃物的回收以及资源化利用或者无害化处理。

本模块按两款分别建模：第1款四项义务合取（依法回收、资源化利用或无害化处理、不得随意丢弃、防止污染）；第2款县级政府采取措施与支持回收处理两项合取。
本模块不认定立法缺陷；回收、利用处理及污染防止的认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.AgriculturalInputWaste

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 依法对农业投入品包装物、废弃物进行回收。 -/
  recoversAgriculturalInputPackagingAndWasteAccordingToLaw : FactStatus
  /-- 对回收物进行资源化利用或者无害化处理。 -/
  carriesOutResourceUtilizationOrHarmlessTreatment : FactStatus
  /-- 不得随意丢弃。 -/
  doesNotDiscardAtWill : FactStatus
  /-- 防止黑土地污染。 -/
  preventsBlackSoilPollution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 18 "1"
       "农业投入品生产者、经营者和使用者应当依法对农药、肥料、农用薄膜等农业投入品的包装物、废弃物进行回收以及资源化利用或者无害化处理，不得随意丢弃，防止黑土地污染。"
     methods := [.literal]
     conclusion := "第18条第1款四项义务全部成立的，第1款要求成立；任一项不成立的不成立。"
     scopeNote := "只核第18条第1款农业投入品生产者、经营者和使用者四项义务：农药肥料农用薄膜等“等农业投入品”、依法回收、资源化利用或无害化处理、随意丢弃及污染防止的认定由外部事实或有权解释核定。"
     externalFacts := ["是否依法对农业投入品包装物、废弃物进行回收", "是否进行资源化利用或者无害化处理", "是否不得随意丢弃", "是否防止黑土地污染"] },
   fun f =>
     (f.recoversAgriculturalInputPackagingAndWasteAccordingToLaw.and
        f.carriesOutResourceUtilizationOrHarmlessTreatment).and
        (f.doesNotDiscardAtWill.and
          f.preventsBlackSoilPollution)⟩

theorem art18_paragraph1_iff (f : Paragraph1Facts) :
    art18Paragraph1.expected f = .established ↔
      (f.recoversAgriculturalInputPackagingAndWasteAccordingToLaw = .established ∧
        f.carriesOutResourceUtilizationOrHarmlessTreatment = .established ∧
        f.doesNotDiscardAtWill = .established ∧
        f.preventsBlackSoilPollution = .established) := by
  unfold art18Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_paragraph1_negated_iff (f : Paragraph1Facts) :
    art18Paragraph1.expected f = .negated ↔
      (f.recoversAgriculturalInputPackagingAndWasteAccordingToLaw = .negated ∨
        f.carriesOutResourceUtilizationOrHarmlessTreatment = .negated ∨
        f.doesNotDiscardAtWill = .negated ∨
        f.preventsBlackSoilPollution = .negated) := by
  unfold art18Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_paragraph1_edges :
    art18Paragraph1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art18Paragraph1.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art18Paragraph1.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art18Paragraph1.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art18Paragraph1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art18Paragraph1.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2Facts where
  /-- 县级人民政府采取措施。 -/
  countyGovernmentsTakeMeasures : FactStatus
  /-- 支持农业投入品包装物、废弃物的回收以及资源化利用或者无害化处理。 -/
  supportsRecoveryAndResourceUtilizationOrHarmlessTreatment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18Paragraph2 :
    LegalModel (Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 18 "2"
       "县级人民政府应当采取措施，支持农药、肥料、农用薄膜等农业投入品包装物、废弃物的回收以及资源化利用或者无害化处理。"
     methods := [.literal]
     conclusion := "县级人民政府采取措施 ∧ 支持农业投入品包装物、废弃物回收利用或无害化处理 两项均成立 → 第18条第2款要求成立。"
     scopeNote := "只核第18条第2款县级人民政府采取措施支持回收处理：县级人民政府主体、措施及农药肥料农用薄膜等农业投入品范围由外部事实或有权解释核定。"
     externalFacts := ["县级人民政府是否采取措施", "是否支持农业投入品包装物、废弃物的回收以及资源化利用或者无害化处理"] },
   fun f =>
     f.countyGovernmentsTakeMeasures.and
       f.supportsRecoveryAndResourceUtilizationOrHarmlessTreatment⟩

theorem art18_paragraph2_iff (f : Paragraph2Facts) :
    art18Paragraph2.expected f = .established ↔
      (f.countyGovernmentsTakeMeasures = .established ∧
        f.supportsRecoveryAndResourceUtilizationOrHarmlessTreatment = .established) := by
  unfold art18Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art18_paragraph2_negated_iff (f : Paragraph2Facts) :
    art18Paragraph2.expected f = .negated ↔
      (f.countyGovernmentsTakeMeasures = .negated ∨
        f.supportsRecoveryAndResourceUtilizationOrHarmlessTreatment = .negated) := by
  unfold art18Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art18_paragraph2_edges :
    art18Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art18Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art18Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art18Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art18Paragraph1.reading.source.provision.article.base,
        art18Paragraph1.reading.source.provision.paragraph),
     (art18Paragraph2.reading.source.provision.article.base,
        art18Paragraph2.reading.source.provision.paragraph)] =
      [(18, "1"), (18, "2")] := rfl

end CnLaw.Semantics.BlackSoil.AgriculturalInputWaste

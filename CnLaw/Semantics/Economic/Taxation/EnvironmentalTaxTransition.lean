import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第二十八条：征收环境保护税与停止征收排污费

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第二十八条：

自本法施行之日起，依照本法规定征收环境保护税，不再征收排污费。

本模块核验第28条两项要求：自本法施行之日起依照本法规定征收环境保护税、不再征收排污费。
本模块不认定立法缺陷；本法施行日期、征收行为及排污费停征事实，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTransition

open CnLaw CnLaw.Organization

@[legal_model] structure Art28Facts where
  /-- 自本法施行之日起依照本法规定征收环境保护税。 -/
  collectsEnvironmentalProtectionTaxAccordingToThisLawFromCommencement : FactStatus
  /-- 自本法施行之日起不再征收排污费。 -/
  ceasesCollectingSewageFeeFromCommencement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28 :
    LegalModel (Art28Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 28 "1"
       "自本法施行之日起，依照本法规定征收环境保护税，不再征收排污费。"
     methods := [.literal]
     conclusion := "自本法施行之日起依照本法规定征收环境保护税 ∧ 不再征收排污费 两项均成立 → 第28条要求成立。"
     scopeNote := "只核第28条两项要求：本法施行日期、环境保护税征收及排污费停征事实的认定由外部事实或有权解释核定；具体施行日期见第29条。"
     externalFacts := ["自本法施行之日起是否依照本法规定征收环境保护税", "自本法施行之日起是否不再征收排污费"] },
   fun f =>
     f.collectsEnvironmentalProtectionTaxAccordingToThisLawFromCommencement.and
       f.ceasesCollectingSewageFeeFromCommencement⟩

theorem art28_iff (f : Art28Facts) :
    art28.expected f = .established ↔
      (f.collectsEnvironmentalProtectionTaxAccordingToThisLawFromCommencement = .established ∧
        f.ceasesCollectingSewageFeeFromCommencement = .established) := by
  unfold art28
  simp only [FactStatus.and_eq_established_iff]

theorem art28_negated_iff (f : Art28Facts) :
    art28.expected f = .negated ↔
      (f.collectsEnvironmentalProtectionTaxAccordingToThisLawFromCommencement = .negated ∨
        f.ceasesCollectingSewageFeeFromCommencement = .negated) := by
  unfold art28
  simp only [FactStatus.and_eq_negated_iff]

theorem art28_edges :
    art28.expected ⟨.established, .established⟩ = .established ∧
    art28.expected ⟨.negated, .established⟩ = .negated ∧
    art28.expected ⟨.established, .negated⟩ = .negated ∧
    art28.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art28.reading.source.provision.article.base,
      art28.reading.source.provision.paragraph) = (28, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxTransition

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第三条：应税污染物定义

现行《中华人民共和国环境保护税法》（`cn_05_049`，2025-10-28 修正并施行）第三条：

本法所称应税污染物，是指本法所附《环境保护税税目税额表》、《应税污染物和当量值表》规定的大气污染物、水污染物、固体废物和噪声。

本模块核验第3条应税污染物四类法定类别：大气污染物、水污染物、固体废物和噪声，具体范围由所附两表规定。
本模块不认定立法缺陷；具体污染物是否落入附表税目及当量值范围，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutants

open CnLaw CnLaw.Organization

@[legal_model] structure Art3Facts where
  /-- 大气污染物属于附表规定的应税污染物。 -/
  airPollutantsSpecifiedInAttachedTablesAreTaxablePollutants : FactStatus
  /-- 水污染物属于附表规定的应税污染物。 -/
  waterPollutantsSpecifiedInAttachedTablesAreTaxablePollutants : FactStatus
  /-- 固体废物属于附表规定的应税污染物。 -/
  solidWasteSpecifiedInAttachedTablesIsTaxablePollutant : FactStatus
  /-- 噪声属于附表规定的应税污染物。 -/
  noiseSpecifiedInAttachedTablesIsTaxablePollutant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3 :
    LegalModel (Art3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_049", "2025-10-28"⟩ 3 "1"
       "本法所称应税污染物，是指本法所附《环境保护税税目税额表》、《应税污染物和当量值表》规定的大气污染物、水污染物、固体废物和噪声。"
     methods := [.literal]
     conclusion := "第3条四类法定应税污染物均按所附《环境保护税税目税额表》《应税污染物和当量值表》规定的，第3条定义要求成立；任一类不成立的，不成立。"
     scopeNote := "只核第3条四类应税污染物类别：具体污染物是否落入两张附表规定的税目、当量值范围，由外部事实或有权解释核定；条文为四类列举，不另行扩张应税污染物类别。"
     externalFacts := ["大气污染物是否属于附表规定的应税污染物", "水污染物是否属于附表规定的应税污染物", "固体废物是否属于附表规定的应税污染物", "噪声是否属于附表规定的应税污染物"] },
   fun f =>
     (f.airPollutantsSpecifiedInAttachedTablesAreTaxablePollutants.and
        f.waterPollutantsSpecifiedInAttachedTablesAreTaxablePollutants).and
        (f.solidWasteSpecifiedInAttachedTablesIsTaxablePollutant.and
          f.noiseSpecifiedInAttachedTablesIsTaxablePollutant)⟩

theorem art3_iff (f : Art3Facts) :
    art3.expected f = .established ↔
      (f.airPollutantsSpecifiedInAttachedTablesAreTaxablePollutants = .established ∧
        f.waterPollutantsSpecifiedInAttachedTablesAreTaxablePollutants = .established ∧
        f.solidWasteSpecifiedInAttachedTablesIsTaxablePollutant = .established ∧
        f.noiseSpecifiedInAttachedTablesIsTaxablePollutant = .established) := by
  unfold art3
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_negated_iff (f : Art3Facts) :
    art3.expected f = .negated ↔
      (f.airPollutantsSpecifiedInAttachedTablesAreTaxablePollutants = .negated ∨
        f.waterPollutantsSpecifiedInAttachedTablesAreTaxablePollutants = .negated ∨
        f.solidWasteSpecifiedInAttachedTablesIsTaxablePollutant = .negated ∨
        f.noiseSpecifiedInAttachedTablesIsTaxablePollutant = .negated) := by
  unfold art3
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_edges :
    art3.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art3.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art3.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art3.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art3.reading.source.provision.article.base,
      art3.reading.source.provision.paragraph) = (3, "1") := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxPollutants

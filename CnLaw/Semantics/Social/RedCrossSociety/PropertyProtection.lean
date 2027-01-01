import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第二十五条：红十字会财产的禁止性保护

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第二十五条：

任何组织和个人不得私分、挪用、截留或者侵占红十字会的财产。

本模块核验第25条禁止性规则：不存在私分、挪用、截留或者侵占红十字会财产行为 → 第25条要求成立。
上述行为的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.PropertyProtection

open CnLaw CnLaw.Organization

@[legal_model] structure PropertyProtectionFacts where
  /-- 私分红十字会财产。 -/
  privatelyDistributesProperty : FactStatus
  /-- 挪用红十字会财产。 -/
  misappropriatesProperty : FactStatus
  /-- 截留红十字会财产。 -/
  retainsProperty : FactStatus
  /-- 侵占红十字会财产。 -/
  embezzlesProperty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25PropertyProtection :
    LegalModel (PropertyProtectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 25 "1"
       "任何组织和个人不得私分、挪用、截留或者侵占红十字会的财产。"
     methods := [.literal]
     conclusion := "任何组织和个人不存在私分、挪用、截留或者侵占红十字会财产行为的，第25条要求成立；存在任一行为的，不成立。"
     scopeNote := "只核第25条禁止性规则：私分、挪用、截留、侵占行为的认定由外部事实或有权解释核定。"
     externalFacts := ["任何组织和个人是否存在私分、挪用、截留或者侵占红十字会财产的行为。"] },
   fun f =>
     (((f.privatelyDistributesProperty.or f.misappropriatesProperty).or
        f.retainsProperty).or f.embezzlesProperty).not⟩

theorem art25_property_protection_iff (f : PropertyProtectionFacts) :
    art25PropertyProtection.expected f = .established ↔
      (f.privatelyDistributesProperty = .negated ∧
        f.misappropriatesProperty = .negated ∧
        f.retainsProperty = .negated ∧
        f.embezzlesProperty = .negated) := by
  unfold art25PropertyProtection
  simp only [FactStatus.not_eq_established_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art25_property_protection_negated_iff (f : PropertyProtectionFacts) :
    art25PropertyProtection.expected f = .negated ↔
      (f.privatelyDistributesProperty = .established ∨
        f.misappropriatesProperty = .established ∨
        f.retainsProperty = .established ∨
        f.embezzlesProperty = .established) := by
  unfold art25PropertyProtection
  simp only [FactStatus.not_eq_negated_iff, FactStatus.or_eq_established_iff]
  grind

theorem art25_property_protection_edges :
    art25PropertyProtection.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art25PropertyProtection.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art25PropertyProtection.expected ⟨.negated, .established, .negated, .negated⟩ = .negated ∧
    art25PropertyProtection.expected ⟨.negated, .negated, .established, .negated⟩ = .negated ∧
    art25PropertyProtection.expected ⟨.negated, .negated, .negated, .established⟩ = .negated ∧
    art25PropertyProtection.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art25PropertyProtection.reading.source.provision.article.base,
        art25PropertyProtection.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(25, "1")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.PropertyProtection

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第二十六条：对等原则

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第二十六条：

如果外国给予中国驻该国使馆、使馆人员以及临时去该国的有关人员的外交特权与豁免，低于中国按本条例给予该国驻中国使馆、使馆人员以及临时来中国的有关人员的外交特权与豁免，中国政府根据对等原则，可以给予该国驻中国使馆、使馆人员以及临时来中国的有关人员以相应的外交特权与豁免。

本模块核验第26条：外国给予中国外交特权豁免低于中国按本条例给予该国相应人员 ∧ 中国政府根据对等原则可以给予相应外交特权与豁免 → 第26条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Reciprocity

open CnLaw CnLaw.Organization

@[legal_model] structure ReciprocityFacts where
  /-- 外国给予中国驻该国使馆、人员及临时去该国人员的特权豁免低于中国按本条例给予该国人员的特权豁免。 -/
  foreignStateGrantsLowerPrivileges : FactStatus
  /-- 中国政府根据对等原则可以给予该国相应人员相应的外交特权与豁免。 -/
  chineseGovernmentGrantsCorrespondingPrivilegesOnReciprocity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26Reciprocity :
    LegalModel (ReciprocityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 26 "1"
       "如果外国给予中国驻该国使馆、使馆人员以及临时去该国的有关人员的外交特权与豁免，低于中国按本条例给予该国驻中国使馆、使馆人员以及临时来中国的有关人员的外交特权与豁免，中国政府根据对等原则，可以给予该国驻中国使馆、使馆人员以及临时来中国的有关人员以相应的外交特权与豁免。"
     methods := [.literal]
     conclusion := "外国给予我国相应人员特权豁免低于我国按本条例给予该国人员 ∨ 中国政府根据对等原则可以给予该国相应人员相应特权豁免的，第26条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第26条两要件：外国给予特权豁免比较及对等原则下给予相应特权豁免的认定由外部事实或有权解释核定；“可以给予”为裁量性规范，由输入事实标明是否给予。"
     externalFacts := ["外国给予中国驻该国使馆、人员及临时去该国人员的特权豁免是否低于中国按本条例给予该国人员的特权豁免，中国政府是否根据对等原则给予该国相应人员相应的外交特权与豁免。"] },
   fun f =>
     f.foreignStateGrantsLowerPrivileges.and
       f.chineseGovernmentGrantsCorrespondingPrivilegesOnReciprocity⟩

theorem art26_reciprocity_iff (f : ReciprocityFacts) :
    art26Reciprocity.expected f = .established ↔
      (f.foreignStateGrantsLowerPrivileges = .established ∧
        f.chineseGovernmentGrantsCorrespondingPrivilegesOnReciprocity = .established) := by
  unfold art26Reciprocity
  simp only [FactStatus.and_eq_established_iff]

theorem art26_reciprocity_negated_iff (f : ReciprocityFacts) :
    art26Reciprocity.expected f = .negated ↔
      (f.foreignStateGrantsLowerPrivileges = .negated ∨
        f.chineseGovernmentGrantsCorrespondingPrivilegesOnReciprocity = .negated) := by
  unfold art26Reciprocity
  simp only [FactStatus.and_eq_negated_iff]

theorem art26_reciprocity_edges :
    art26Reciprocity.expected ⟨.established, .established⟩ = .established ∧
    art26Reciprocity.expected ⟨.negated, .established⟩ = .negated ∧
    art26Reciprocity.expected ⟨.established, .negated⟩ = .negated ∧
    art26Reciprocity.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art26Reciprocity.reading.source.provision.article.base,
        art26Reciprocity.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(26, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Reciprocity

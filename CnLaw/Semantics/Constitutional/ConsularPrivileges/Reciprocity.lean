import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第二十六条：对等原则

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第二十六条：

如果外国给予中国驻该国领馆、领馆成员以及途经或者临时去该国的中国驻第三国领事官员的领事特权与豁免，不同于中国给予该国驻中国领馆、领馆成员以及途经或者临时来中国的该国驻第三国领事官员的领事特权与豁免，中国政府根据对等原则，可以给予该国驻中国领馆、领馆成员以及途经或者临时来中国的该国驻第三国领事官员以相应的领事特权与豁免。

本模块核验第26条：外国给予中国相应人员领事特权豁免不同于中国给予该国相应人员 ∧ 中国政府根据对等原则可以给予相应领事特权与豁免 → 第26条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.Reciprocity

open CnLaw CnLaw.Organization

@[legal_model] structure ReciprocityFacts where
  /-- 外国给予中国驻该国领馆、领馆成员及途经或临时去该国的中国驻第三国领事官员的特权豁免不同于中国给予该国相应人员的特权豁免。 -/
  foreignStateGrantsDifferentConsularPrivileges : FactStatus
  /-- 中国政府根据对等原则可以给予该国驻中国领馆、领馆成员及途经或临时来中国的该国驻第三国领事官员相应的领事特权与豁免。 -/
  chineseGovernmentGrantsCorrespondingConsularPrivilegesOnReciprocity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26Reciprocity :
    LegalModel (ReciprocityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_019", "1990-10-30"⟩ 26 "1"
       "如果外国给予中国驻该国领馆、领馆成员以及途经或者临时去该国的中国驻第三国领事官员的领事特权与豁免，不同于中国给予该国驻中国领馆、领馆成员以及途经或者临时来中国的该国驻第三国领事官员的领事特权与豁免，中国政府根据对等原则，可以给予该国驻中国领馆、领馆成员以及途经或者临时来中国的该国驻第三国领事官员以相应的领事特权与豁免。"
     methods := [.literal]
     conclusion := "外国给予中国相应人员领事特权豁免不同于中国给予该国相应人员 ∧ 中国政府根据对等原则可以给予相应领事特权豁免的，第26条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第26条两要件：特权豁免差异比较及对等原则下给予相应特权豁免的认定由外部事实或有权解释核定；“可以给予”为裁量性规范，由输入事实标明是否给予。"
     externalFacts := ["外国给予中国驻该国领馆、领馆成员及途经或临时去该国的中国驻第三国领事官员的领事特权与豁免是否不同于中国给予该国相应人员的领事特权与豁免，中国政府是否根据对等原则给予该国相应人员相应的领事特权与豁免。"] },
   fun f =>
     f.foreignStateGrantsDifferentConsularPrivileges.and
       f.chineseGovernmentGrantsCorrespondingConsularPrivilegesOnReciprocity⟩

theorem art26_reciprocity_iff (f : ReciprocityFacts) :
    art26Reciprocity.expected f = .established ↔
      (f.foreignStateGrantsDifferentConsularPrivileges = .established ∧
        f.chineseGovernmentGrantsCorrespondingConsularPrivilegesOnReciprocity = .established) := by
  unfold art26Reciprocity
  simp only [FactStatus.and_eq_established_iff]

theorem art26_reciprocity_negated_iff (f : ReciprocityFacts) :
    art26Reciprocity.expected f = .negated ↔
      (f.foreignStateGrantsDifferentConsularPrivileges = .negated ∨
        f.chineseGovernmentGrantsCorrespondingConsularPrivilegesOnReciprocity = .negated) := by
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

end CnLaw.Semantics.Constitutional.ConsularPrivileges.Reciprocity

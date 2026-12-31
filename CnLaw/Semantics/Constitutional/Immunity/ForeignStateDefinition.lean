import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第二条：外国国家的定义

现行《中华人民共和国外国国家豁免法》（`cn_02_052`，2023-09-01 通过，2024-01-01 施行）第二条：

本法所称的外国国家包括：
（一）外国主权国家；
（二）外国主权国家的国家机关或者组成部分；
（三）外国主权国家授权行使主权权力且基于该项授权从事活动的组织或者个人。

本模块核验第2条：属于外国主权国家 ∨ 外国主权国家的国家机关或组成部分 ∨ 外国主权国家授权行使主权权力且基于授权从事活动的组织或个人 → 属于本法所称外国国家。
各项外延的具体认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition

open CnLaw CnLaw.Organization

@[legal_model] structure ForeignStateDefinitionFacts where
  /-- 外国主权国家（第（一）项）。 -/
  foreignSovereignState : FactStatus
  /-- 外国主权国家的国家机关或者组成部分（第（二）项）。 -/
  organOrComponentOfForeignSovereignState : FactStatus
  /-- 外国主权国家授权行使主权权力且基于该项授权从事活动的组织或者个人（第（三）项）。 -/
  authorizedOrgOrIndividualExercisingSovereignPower : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2ForeignStateDefinition :
    LegalModel (ForeignStateDefinitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2023-09-01"⟩ 2 "1"
       "本法所称的外国国家包括：\n（一）外国主权国家；\n（二）外国主权国家的国家机关或者组成部分；\n（三）外国主权国家授权行使主权权力且基于该项授权从事活动的组织或者个人。"
     methods := [.literal]
     conclusion := "外国主权国家 ∨ 其国家机关或组成部分 ∨ 其授权行使主权权力且基于授权从事活动的组织或个人的，属于本法所称外国国家；三项均不成立的，不属于。"
     scopeNote := "只核第2条三项择一；各项外延的认定由外部事实或有权解释核定。"
     externalFacts := ["是否外国主权国家，是否外国主权国家的国家机关或者组成部分，是否外国主权国家授权行使主权权力且基于该项授权从事活动的组织或者个人。"] },
   fun f =>
     (f.foreignSovereignState.or
        f.organOrComponentOfForeignSovereignState).or
        f.authorizedOrgOrIndividualExercisingSovereignPower⟩

theorem art2_foreign_state_definition_iff (f : ForeignStateDefinitionFacts) :
    art2ForeignStateDefinition.expected f = .established ↔
      (f.foreignSovereignState = .established ∨
        f.organOrComponentOfForeignSovereignState = .established ∨
        f.authorizedOrgOrIndividualExercisingSovereignPower = .established) := by
  unfold art2ForeignStateDefinition
  simp only [FactStatus.or_eq_established_iff, or_assoc]

theorem art2_foreign_state_definition_negated_iff (f : ForeignStateDefinitionFacts) :
    art2ForeignStateDefinition.expected f = .negated ↔
      (f.foreignSovereignState = .negated ∧
        f.organOrComponentOfForeignSovereignState = .negated ∧
        f.authorizedOrgOrIndividualExercisingSovereignPower = .negated) := by
  unfold art2ForeignStateDefinition
  simp only [FactStatus.or_eq_negated_iff, and_assoc]

theorem art2_foreign_state_definition_edges :
    art2ForeignStateDefinition.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art2ForeignStateDefinition.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art2ForeignStateDefinition.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art2ForeignStateDefinition.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art2ForeignStateDefinition.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art2ForeignStateDefinition.reading.source.provision.article.base,
        art2ForeignStateDefinition.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(2, "1")] := rfl

end CnLaw.Semantics.Constitutional.Immunity.ForeignStateDefinition

import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第二十二条：国际条约与本法不同规定的适用

现行《中华人民共和国外国国家豁免法》（`cn_02_052`，2023-09-01 通过，2024-01-01 施行）第二十二条：

中华人民共和国缔结或者参加的国际条约同本法有不同规定的，适用该国际条约的规定，但中华人民共和国声明保留的条款除外。

本模块核验第22条：中国缔结或参加的国际条约同本法有不同规定 ∧ 适用该国际条约的规定 ∧ 不属于中国声明保留的条款 → 第22条要求成立。
条约适用与保留条款的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules

open CnLaw CnLaw.Organization

@[legal_model] structure TreatyConflictRulesFacts where
  /-- 中国缔结或参加的国际条约同本法有不同规定。 -/
  treatyDifferentProvisionsFromThisLaw : FactStatus
  /-- 适用该国际条约的规定。 -/
  appliesInternationalTreatyProvisions : FactStatus
  /-- 不属于中国声明保留的条款。 -/
  notWithinPRCDeclaredReservation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art22TreatyConflictRules :
    LegalModel (TreatyConflictRulesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2023-09-01"⟩ 22 "1"
       "中华人民共和国缔结或者参加的国际条约同本法有不同规定的，适用该国际条约的规定，但中华人民共和国声明保留的条款除外。"
     methods := [.literal]
     conclusion := "条约同本法有不同规定 ∧ 适用条约规定 ∧ 不属于中国声明保留条款的，第22条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第22条三要件：条约不同规定、条约适用与声明保留除外情形的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国缔结或者参加的国际条约同本法有不同规定，是否适用该国际条约的规定，是否不属于中国声明保留的条款。"] },
   fun f =>
     (f.treatyDifferentProvisionsFromThisLaw.and
        f.appliesInternationalTreatyProvisions).and
        f.notWithinPRCDeclaredReservation⟩

theorem art22_treaty_conflict_rules_iff (f : TreatyConflictRulesFacts) :
    art22TreatyConflictRules.expected f = .established ↔
      (f.treatyDifferentProvisionsFromThisLaw = .established ∧
        f.appliesInternationalTreatyProvisions = .established ∧
        f.notWithinPRCDeclaredReservation = .established) := by
  unfold art22TreatyConflictRules
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art22_treaty_conflict_rules_negated_iff (f : TreatyConflictRulesFacts) :
    art22TreatyConflictRules.expected f = .negated ↔
      (f.treatyDifferentProvisionsFromThisLaw = .negated ∨
        f.appliesInternationalTreatyProvisions = .negated ∨
        f.notWithinPRCDeclaredReservation = .negated) := by
  unfold art22TreatyConflictRules
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art22_treaty_conflict_rules_edges :
    art22TreatyConflictRules.expected ⟨.established, .established, .established⟩ = .established ∧
    art22TreatyConflictRules.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art22TreatyConflictRules.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art22TreatyConflictRules.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art22TreatyConflictRules.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art22TreatyConflictRules.reading.source.provision.article.base,
        art22TreatyConflictRules.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(22, "1")] := rfl

end CnLaw.Semantics.Constitutional.Immunity.TreatyConflictRules

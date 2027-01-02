import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第二十七条：国际条约与外交特权豁免协议的优先适用

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第二十七条：

中国缔结或者参加的国际条约另有规定的，按照国际条约的规定办理，但中国声明保留的条款除外。

中国与外国签订的外交特权与豁免协议另有规定的，按照协议的规定执行。

本模块分款核验第27条：
- 第1款：中国缔结或参加的国际条约另有规定 ∧ 按照条约规定办理 ∧ 不属于中国声明保留的条款 → 第1款要求成立。
- 第2款：中国与外国签订的外交特权与豁免协议另有规定 ∧ 按照协议规定执行 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TreatyAndAgreementPriority

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", 27, "1"⟩
  quotation := "中国缔结或者参加的国际条约另有规定的，按照国际条约的规定办理，但中国声明保留的条款除外。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_011", "1986-09-05", 27, "2"⟩
  quotation := "中国与外国签订的外交特权与豁免协议另有规定的，按照协议的规定执行。"

@[legal_model] structure TreatyPriorityFacts where
  /-- 中国缔结或者参加的国际条约另有规定。 -/
  internationalTreatyProvidesOtherwise : FactStatus
  /-- 按照国际条约的规定办理。 -/
  followsTreatyProvisions : FactStatus
  /-- 属于中国声明保留的条款。 -/
  clauseReservedByChina : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27TreatyPriority :
    LegalModel (TreatyPriorityFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "中国缔结或参加的国际条约另有规定 ∧ 按照条约规定办理 ∧ 不属于中国声明保留条款的，第27条第1款要求成立；否则不成立。"
     scopeNote := "只核第27条第1款三要件：条约另有规定、按照条约办理及中国声明保留条款的认定由外部事实或有权解释核定。"
     externalFacts := ["中国缔结或者参加的国际条约是否另有规定，是否按照国际条约的规定办理，是否属于中国声明保留的条款。"] },
   fun f =>
     (f.internationalTreatyProvidesOtherwise.and f.followsTreatyProvisions).and
        f.clauseReservedByChina.not⟩

theorem art27_treaty_priority_iff (f : TreatyPriorityFacts) :
    art27TreatyPriority.expected f = .established ↔
      (f.internationalTreatyProvidesOtherwise = .established ∧
        f.followsTreatyProvisions = .established ∧
        f.clauseReservedByChina = .negated) := by
  unfold art27TreatyPriority
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art27_treaty_priority_negated_iff (f : TreatyPriorityFacts) :
    art27TreatyPriority.expected f = .negated ↔
      (f.internationalTreatyProvidesOtherwise = .negated ∨
        f.followsTreatyProvisions = .negated ∨
        f.clauseReservedByChina = .established) := by
  unfold art27TreatyPriority
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art27_treaty_priority_edges :
    art27TreatyPriority.expected ⟨.established, .established, .negated⟩ = .established ∧
    art27TreatyPriority.expected ⟨.established, .established, .established⟩ = .negated ∧
    art27TreatyPriority.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art27TreatyPriority.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art27TreatyPriority.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure AgreementPriorityFacts where
  /-- 中国与外国签订的外交特权与豁免协议另有规定。 -/
  diplomaticAgreementProvidesOtherwise : FactStatus
  /-- 按照协议的规定执行。 -/
  followsAgreementProvisions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27AgreementPriority :
    LegalModel (AgreementPriorityFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "中国与外国签订的外交特权与豁免协议另有规定 ∧ 按照协议规定执行的，第27条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第27条第2款两要件：外交特权豁免协议另有规定与按照协议执行的认定由外部事实或有权解释核定。"
     externalFacts := ["中国与外国签订的外交特权与豁免协议是否另有规定，是否按照协议的规定执行。"] },
   fun f =>
     f.diplomaticAgreementProvidesOtherwise.and f.followsAgreementProvisions⟩

theorem art27_agreement_priority_iff (f : AgreementPriorityFacts) :
    art27AgreementPriority.expected f = .established ↔
      (f.diplomaticAgreementProvidesOtherwise = .established ∧
        f.followsAgreementProvisions = .established) := by
  unfold art27AgreementPriority
  simp only [FactStatus.and_eq_established_iff]

theorem art27_agreement_priority_negated_iff (f : AgreementPriorityFacts) :
    art27AgreementPriority.expected f = .negated ↔
      (f.diplomaticAgreementProvidesOtherwise = .negated ∨
        f.followsAgreementProvisions = .negated) := by
  unfold art27AgreementPriority
  simp only [FactStatus.and_eq_negated_iff]

theorem art27_agreement_priority_edges :
    art27AgreementPriority.expected ⟨.established, .established⟩ = .established ∧
    art27AgreementPriority.expected ⟨.negated, .established⟩ = .negated ∧
    art27AgreementPriority.expected ⟨.established, .negated⟩ = .negated ∧
    art27AgreementPriority.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art27TreatyPriority.reading.source.provision.article.base,
        art27TreatyPriority.reading.source.provision.paragraph),
     (art27AgreementPriority.reading.source.provision.article.base,
        art27AgreementPriority.reading.source.provision.paragraph)] =
      [(27, "1"), (27, "2")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TreatyAndAgreementPriority

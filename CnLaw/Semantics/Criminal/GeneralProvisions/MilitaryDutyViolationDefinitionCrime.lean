import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百二十条：军人违反职责罪的定义

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四百二十条：

军人违反职责，危害国家军事利益，依照法律应当受刑罚处罚的行为，是军人违反职责罪。

本模块核验第420条三要件定义：军人违反职责 ∧ 危害国家军事利益 ∧ 依照法律应当受刑罚处罚 → 是军人违反职责罪。
“军人”“违反职责”“危害国家军事利益”“依照法律应当受刑罚处罚”的认定，本章各具体犯罪（第421条至第451条）的构成要件，均不在本模型。

本模块不认定立法缺陷。“军人”“违反职责”“危害国家军事利益”“依照法律应当受刑罚处罚”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalMilitaryDutyViolation

open CnLaw CnLaw.Organization

/-! ## 第420条：军人违反职责罪的三要件定义 -/

@[legal_model] structure MilitaryDutyViolationFacts where
  /-- 军人违反职责。 -/
  soldierViolatesDuties : FactStatus
  /-- 危害国家军事利益。 -/
  harmsNationalMilitaryInterests : FactStatus
  /-- 依照法律应当受刑罚处罚。 -/
  punishableByLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art420Definition :
    LegalModel (MilitaryDutyViolationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 420 "1"
       "军人违反职责，危害国家军事利益，依照法律应当受刑罚处罚的行为，是军人违反职责罪。"
     methods := [.literal]
     conclusion := "军人违反职责 ∧ 危害国家军事利益 ∧ 依照法律应当受刑罚处罚的，是第420条军人违反职责罪；三要件之一不成立的不成立。"
     scopeNote := "只核第420条军人违反职责罪的三要件定义：“军人”“违反职责”“危害国家军事利益”“依照法律应当受刑罚处罚”的认定由外部事实或有权解释核定；本章各具体犯罪的构成要件不在本模型。"
     externalFacts := ["是否军人违反职责，是否危害国家军事利益，是否依照法律应当受刑罚处罚。"] },
   fun f =>
     (f.soldierViolatesDuties.and f.harmsNationalMilitaryInterests).and
       f.punishableByLaw⟩

theorem art420_definition_iff (f : MilitaryDutyViolationFacts) :
    art420Definition.expected f = .established ↔
      (f.soldierViolatesDuties = .established ∧
        f.harmsNationalMilitaryInterests = .established ∧
        f.punishableByLaw = .established) := by
  unfold art420Definition
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art420_definition_negated_iff (f : MilitaryDutyViolationFacts) :
    art420Definition.expected f = .negated ↔
      (f.soldierViolatesDuties = .negated ∨
        f.harmsNationalMilitaryInterests = .negated ∨
        f.punishableByLaw = .negated) := by
  unfold art420Definition
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art420_definition_edges :
    art420Definition.expected ⟨.established, .established, .established⟩ = .established ∧
    art420Definition.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art420Definition.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art420Definition.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art420Definition.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art420Definition.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art420Definition.reading.source.provision.article.base,
        art420Definition.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(420, "1")] := rfl

end CnLaw.Semantics.CriminalMilitaryDutyViolation

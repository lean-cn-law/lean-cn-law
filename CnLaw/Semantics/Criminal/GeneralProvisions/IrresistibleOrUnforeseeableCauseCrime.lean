import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第十六条：不可抗力与意外事件

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第十六条：

行为在客观上虽然造成了损害结果，但是不是出于故意或者过失，而是由于不能抗拒或者不能预见的原因所引起的，不是犯罪。

本模块核验第16条不构成犯罪的三项条件：行为在客观上造成了损害结果 ∧ 不是出于故意或者过失 ∧ 由于不能抗拒或者不能预见的原因所引起的 → 不是犯罪。
“不能抗拒”“不能预见”“故意或者过失”的认定，第14条故意犯罪与第15条过失犯罪的要件，不在本模型。

本模块不认定立法缺陷。“不能抗拒”“不能预见”“故意或者过失”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalIrresistibleOrUnforeseeableCause

open CnLaw CnLaw.Organization

/-! ## 第16条：不可抗力与意外事件不构成犯罪 -/

@[legal_model] structure IrresistibleOrUnforeseeableCauseFacts where
  /-- 行为在客观上造成了损害结果。 -/
  causesHarmResultObjectively : FactStatus
  /-- 不是出于故意或者过失。 -/
  notDueToIntentOrNegligence : FactStatus
  /-- 由于不能抗拒或者不能预见的原因所引起的。 -/
  dueToIrresistibleOrUnforeseeableCause : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16NoCrime :
    LegalModel (IrresistibleOrUnforeseeableCauseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 16 "1"
       "行为在客观上虽然造成了损害结果，但是不是出于故意或者过失，而是由于不能抗拒或者不能预见的原因所引起的，不是犯罪。"
     methods := [.literal]
     conclusion := "行为在客观上造成了损害结果 ∧ 不是出于故意或者过失 ∧ 由于不能抗拒或者不能预见的原因所引起的，第16条不构成犯罪（不是犯罪）；三要件之一不成立的不适用。"
     scopeNote := "只核第16条不构成犯罪的三要件：“不能抗拒”“不能预见”“故意或者过失”的认定由外部事实或有权解释核定。"
     externalFacts := ["行为是否在客观上造成了损害结果，是否不是出于故意或者过失，是否由于不能抗拒或者不能预见的原因所引起的。"] },
   fun f =>
     (f.causesHarmResultObjectively.and f.notDueToIntentOrNegligence).and
       f.dueToIrresistibleOrUnforeseeableCause⟩

theorem art16_no_crime_iff (f : IrresistibleOrUnforeseeableCauseFacts) :
    art16NoCrime.expected f = .established ↔
      (f.causesHarmResultObjectively = .established ∧
        f.notDueToIntentOrNegligence = .established ∧
        f.dueToIrresistibleOrUnforeseeableCause = .established) := by
  unfold art16NoCrime
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art16_no_crime_negated_iff (f : IrresistibleOrUnforeseeableCauseFacts) :
    art16NoCrime.expected f = .negated ↔
      (f.causesHarmResultObjectively = .negated ∨
        f.notDueToIntentOrNegligence = .negated ∨
        f.dueToIrresistibleOrUnforeseeableCause = .negated) := by
  unfold art16NoCrime
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art16_no_crime_edges :
    art16NoCrime.expected ⟨.established, .established, .established⟩ = .established ∧
    art16NoCrime.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art16NoCrime.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art16NoCrime.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art16NoCrime.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art16NoCrime.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art16NoCrime.reading.source.provision.article.base,
        art16NoCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(16, "1")] := rfl

end CnLaw.Semantics.CriminalIrresistibleOrUnforeseeableCause

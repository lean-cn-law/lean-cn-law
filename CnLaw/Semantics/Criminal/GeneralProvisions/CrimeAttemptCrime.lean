import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二十三条：犯罪未遂

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第二十三条：

已经着手实行犯罪，由于犯罪分子意志以外的原因而未得逞的，是犯罪未遂。

对于未遂犯，可以比照既遂犯从轻或者减轻处罚。

本模块按「构成要件」核验第23条：已经着手实行犯罪 ∧ 未得逞 ∧ 由于犯罪分子意志以外的原因的，构成犯罪未遂。
第二款“对于未遂犯，可以比照既遂犯从轻或者减轻处罚”的从宽裁量，以及未遂与预备、中止的界分，不在本模型。

本模块不认定立法缺陷。“已经着手实行犯罪”“未得逞”“意志以外的原因”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCrimeAttempt

open CnLaw CnLaw.Organization

/-! ## 第23条第一款：犯罪未遂的构成要件 -/

@[legal_model] structure CrimeAttemptFacts where
  /-- 已经着手实行犯罪。 -/
  hasBegunCommission : FactStatus
  /-- 未得逞。 -/
  doesNotSucceed : FactStatus
  /-- 由于犯罪分子意志以外的原因。 -/
  reasonsOutsideOffenderWill : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23Attempt :
    LegalModel (CrimeAttemptFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 23 "1"
       "已经着手实行犯罪，由于犯罪分子意志以外的原因而未得逞的，是犯罪未遂。"
     methods := [.literal]
     conclusion := "已经着手实行犯罪 ∧ 未得逞 ∧ 由于犯罪分子意志以外的原因的，第23条第一款犯罪未遂成立；三要件之一不成立的不成立。"
     scopeNote := "只核第23条第一款犯罪未遂的构成要件：“已经着手实行犯罪”“未得逞”“意志以外的原因”的认定由外部事实或有权解释核定；第二款从宽裁量不在本模型。"
     externalFacts := ["是否已经着手实行犯罪，是否未得逞，是否由于犯罪分子意志以外的原因。"] },
   fun f =>
     (f.hasBegunCommission.and f.doesNotSucceed).and f.reasonsOutsideOffenderWill⟩

theorem art23_attempt_iff (f : CrimeAttemptFacts) :
    art23Attempt.expected f = .established ↔
      (f.hasBegunCommission = .established ∧
        f.doesNotSucceed = .established ∧
        f.reasonsOutsideOffenderWill = .established) := by
  unfold art23Attempt
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art23_attempt_negated_iff (f : CrimeAttemptFacts) :
    art23Attempt.expected f = .negated ↔
      (f.hasBegunCommission = .negated ∨
        f.doesNotSucceed = .negated ∨
        f.reasonsOutsideOffenderWill = .negated) := by
  unfold art23Attempt
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art23_attempt_edges :
    art23Attempt.expected ⟨.established, .established, .established⟩ = .established ∧
    art23Attempt.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art23Attempt.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art23Attempt.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art23Attempt.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art23Attempt.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art23Attempt.reading.source.provision.article.base,
        art23Attempt.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(23, "1")] := rfl

end CnLaw.Semantics.CriminalCrimeAttempt

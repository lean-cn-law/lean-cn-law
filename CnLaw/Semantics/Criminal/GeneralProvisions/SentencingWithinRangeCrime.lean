import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第六十二条：从重处罚、从轻处罚在法定刑限度以内判处

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第六十二条：

犯罪分子具有本法规定的从重处罚、从轻处罚情节的，应当在法定刑的限度以内判处刑罚。

本模块核验第62条的两项要件：具有本法规定的从重处罚、从轻处罚情节 ∧ 在法定刑的限度以内判处刑罚的，第62条的要求获得满足；二要件之一不成立的不满足。
“本法规定的从重处罚、从轻处罚情节”的具体范围与“法定刑的限度”的具体幅度，第63条减轻处罚与第61条量刑根据，不在本模型。

本模块不认定立法缺陷。“本法规定的从重处罚、从轻处罚情节”“法定刑的限度以内”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSentencingWithinRange

open CnLaw CnLaw.Organization

/-! ## 第62条：从重处罚、从轻处罚的二要件 -/

@[legal_model] structure SentencingWithinRangeFacts where
  /-- 具有本法规定的从重处罚、从轻处罚情节。 -/
  hasStatutoryAggravatingOrMitigatingCircumstances : FactStatus
  /-- 在法定刑的限度以内判处刑罚。 -/
  sentencedWithinLegalRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62SentencingWithinRange :
    LegalModel (SentencingWithinRangeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 62 "1"
       "犯罪分子具有本法规定的从重处罚、从轻处罚情节的，应当在法定刑的限度以内判处刑罚。"
     methods := [.literal]
     conclusion := "具有本法规定的从重处罚、从轻处罚情节 ∧ 在法定刑的限度以内判处刑罚的，第62条的要求获得满足；二要件之一不成立的不满足。"
     scopeNote := "只核第62条的二要件：“本法规定的从重处罚、从轻处罚情节”与“法定刑的限度以内”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否具有本法规定的从重处罚、从轻处罚情节，是否在法定刑的限度以内判处刑罚。"] },
   fun f =>
     f.hasStatutoryAggravatingOrMitigatingCircumstances.and
       f.sentencedWithinLegalRange⟩

theorem art62_sentencing_within_range_iff (f : SentencingWithinRangeFacts) :
    art62SentencingWithinRange.expected f = .established ↔
      f.hasStatutoryAggravatingOrMitigatingCircumstances = .established ∧
        f.sentencedWithinLegalRange = .established := by
  unfold art62SentencingWithinRange
  simp only [FactStatus.and_eq_established_iff]

theorem art62_sentencing_within_range_negated_iff (f : SentencingWithinRangeFacts) :
    art62SentencingWithinRange.expected f = .negated ↔
      f.hasStatutoryAggravatingOrMitigatingCircumstances = .negated ∨
        f.sentencedWithinLegalRange = .negated := by
  unfold art62SentencingWithinRange
  simp only [FactStatus.and_eq_negated_iff]

theorem art62_sentencing_within_range_edges :
    art62SentencingWithinRange.expected ⟨.established, .established⟩ = .established ∧
    art62SentencingWithinRange.expected ⟨.negated, .established⟩ = .negated ∧
    art62SentencingWithinRange.expected ⟨.established, .negated⟩ = .negated ∧
    art62SentencingWithinRange.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art62SentencingWithinRange.reading.source.provision.article.base,
        art62SentencingWithinRange.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(62, "1")] := rfl

end CnLaw.Semantics.CriminalSentencingWithinRange

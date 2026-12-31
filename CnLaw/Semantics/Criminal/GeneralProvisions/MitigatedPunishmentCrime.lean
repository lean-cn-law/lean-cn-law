import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第六十三条：减轻处罚

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第六十三条：

第一款：犯罪分子具有本法规定的减轻处罚情节的，应当在法定刑以下判处刑罚；本法规定有数个量刑幅度的，应当在法定量刑幅度的下一个量刑幅度内判处刑罚。

第二款：犯罪分子虽然不具有本法规定的减轻处罚情节，但是根据案件的特殊情况，经最高人民法院核准，也可以在法定刑以下判处刑罚。

本模块核验第63条的三项规则：
第一款前半句：具有本法规定的减轻处罚情节 ∧ 在法定刑以下判处刑罚 → 要求满足；
第一款后半句：具有本法规定的减轻处罚情节 ∧ 本法规定有数个量刑幅度 ∧ 在法定量刑幅度的下一个量刑幅度内判处刑罚 → 要求满足；
第二款：不具有本法规定的减轻处罚情节 ∧ 根据案件的特殊情况 ∧ 经最高人民法院核准 → 也可以在法定刑以下判处刑罚。
“本法规定的减轻处罚情节”“法定刑以下”“下一个量刑幅度”“案件的特殊情况”“最高人民法院核准”的认定，不在本模型。

本模块不认定立法缺陷。“本法规定的减轻处罚情节”“法定刑以下”“下一个量刑幅度”“案件的特殊情况”“最高人民法院核准”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalMitigatedPunishment

open CnLaw CnLaw.Organization

/-! ## 一、第63条第一款前半句：减轻处罚情节与法定刑以下判处 -/

@[legal_model] structure MitigatedPunishmentFacts where
  /-- 具有本法规定的减轻处罚情节。 -/
  hasStatutoryMitigatingCircumstances : FactStatus
  /-- 在法定刑以下判处刑罚。 -/
  sentencedBelowStatutoryRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63ParagraphOneBelowRange :
    LegalModel (MitigatedPunishmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 63 "1"
       "犯罪分子具有本法规定的减轻处罚情节的，应当在法定刑以下判处刑罚；本法规定有数个量刑幅度的，应当在法定量刑幅度的下一个量刑幅度内判处刑罚。"
     methods := [.literal]
     conclusion := "具有本法规定的减轻处罚情节 ∧ 在法定刑以下判处刑罚的，第63条第一款前半句的要求获得满足；二要件之一不成立的不满足。"
     scopeNote := "只核第63条第一款前半句的二要件：“本法规定的减轻处罚情节”“法定刑以下”的认定由外部事实或有权解释核定；多个量刑幅度时的下一个量刑幅度规则见本模块另一模型。"
     externalFacts := ["是否具有本法规定的减轻处罚情节，是否在法定刑以下判处刑罚。"] },
   fun f =>
     f.hasStatutoryMitigatingCircumstances.and f.sentencedBelowStatutoryRange⟩

theorem art63_paragraph_one_below_range_iff (f : MitigatedPunishmentFacts) :
    art63ParagraphOneBelowRange.expected f = .established ↔
      f.hasStatutoryMitigatingCircumstances = .established ∧
        f.sentencedBelowStatutoryRange = .established := by
  unfold art63ParagraphOneBelowRange
  simp only [FactStatus.and_eq_established_iff]

theorem art63_paragraph_one_below_range_negated_iff (f : MitigatedPunishmentFacts) :
    art63ParagraphOneBelowRange.expected f = .negated ↔
      f.hasStatutoryMitigatingCircumstances = .negated ∨
        f.sentencedBelowStatutoryRange = .negated := by
  unfold art63ParagraphOneBelowRange
  simp only [FactStatus.and_eq_negated_iff]

theorem art63_paragraph_one_below_range_edges :
    art63ParagraphOneBelowRange.expected ⟨.established, .established⟩ = .established ∧
    art63ParagraphOneBelowRange.expected ⟨.negated, .established⟩ = .negated ∧
    art63ParagraphOneBelowRange.expected ⟨.established, .negated⟩ = .negated ∧
    art63ParagraphOneBelowRange.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第63条第一款后半句：数个量刑幅度时在下一个量刑幅度内判处 -/

@[legal_model] structure MultipleRangesMitigationFacts where
  /-- 具有本法规定的减轻处罚情节。 -/
  hasStatutoryMitigatingCircumstances : FactStatus
  /-- 本法规定有数个量刑幅度。 -/
  hasMultipleSentencingRanges : FactStatus
  /-- 在法定量刑幅度的下一个量刑幅度内判处刑罚。 -/
  sentencedInNextLowerRange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63ParagraphOneNextRange :
    LegalModel (MultipleRangesMitigationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 63 "1"
       "本法规定有数个量刑幅度的，应当在法定量刑幅度的下一个量刑幅度内判处刑罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 63 "1"
         "犯罪分子具有本法规定的减轻处罚情节的，应当在法定刑以下判处刑罚",
         .relatedProvision,
         "第63条第一款前半句规定减轻处罚的一般规则（法定刑以下）；后半句规定本法规定有数个量刑幅度时的下一个量刑幅度规则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "具有本法规定的减轻处罚情节 ∧ 本法规定有数个量刑幅度 ∧ 在法定量刑幅度的下一个量刑幅度内判处刑罚的，第63条第一款后半句的要求获得满足；三要件之一不成立的不满足。"
     scopeNote := "只核第63条第一款后半句的三要件：“本法规定有数个量刑幅度”“下一个量刑幅度”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否具有本法规定的减轻处罚情节，是否本法规定有数个量刑幅度，是否在下一个量刑幅度内判处刑罚。"] },
   fun f =>
     (f.hasStatutoryMitigatingCircumstances.and
        f.hasMultipleSentencingRanges).and
       f.sentencedInNextLowerRange⟩

theorem art63_paragraph_one_next_range_iff (f : MultipleRangesMitigationFacts) :
    art63ParagraphOneNextRange.expected f = .established ↔
      (f.hasStatutoryMitigatingCircumstances = .established ∧
        f.hasMultipleSentencingRanges = .established ∧
        f.sentencedInNextLowerRange = .established) := by
  unfold art63ParagraphOneNextRange
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art63_paragraph_one_next_range_negated_iff (f : MultipleRangesMitigationFacts) :
    art63ParagraphOneNextRange.expected f = .negated ↔
      (f.hasStatutoryMitigatingCircumstances = .negated ∨
        f.hasMultipleSentencingRanges = .negated ∨
        f.sentencedInNextLowerRange = .negated) := by
  unfold art63ParagraphOneNextRange
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art63_paragraph_one_next_range_edges :
    art63ParagraphOneNextRange.expected ⟨.established, .established, .established⟩ = .established ∧
    art63ParagraphOneNextRange.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art63ParagraphOneNextRange.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art63ParagraphOneNextRange.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art63ParagraphOneNextRange.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art63ParagraphOneNextRange.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第63条第二款：特殊情况经最高人民法院核准减轻处罚 -/

@[legal_model] structure SupremeCourtApprovedMitigationFacts where
  /-- 不具有本法规定的减轻处罚情节。 -/
  lacksStatutoryMitigatingCircumstances : FactStatus
  /-- 根据案件的特殊情况。 -/
  specialCaseCircumstances : FactStatus
  /-- 经最高人民法院核准。 -/
  approvedBySupremePeopleCourt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63ParagraphTwoApproval :
    LegalModel (SupremeCourtApprovedMitigationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 63 "2"
       "犯罪分子虽然不具有本法规定的减轻处罚情节，但是根据案件的特殊情况，经最高人民法院核准，也可以在法定刑以下判处刑罚。"
     methods := [.literal]
     conclusion := "不具有本法规定的减轻处罚情节 ∧ 根据案件的特殊情况 ∧ 经最高人民法院核准的，第63条第二款也可以在法定刑以下判处刑罚的要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第63条第二款“也可以在法定刑以下判处刑罚”的要件：“案件的特殊情况”“最高人民法院核准”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否不具有本法规定的减轻处罚情节，是否根据案件的特殊情况，是否经最高人民法院核准。"] },
   fun f =>
     (f.lacksStatutoryMitigatingCircumstances.and
        f.specialCaseCircumstances).and
       f.approvedBySupremePeopleCourt⟩

theorem art63_paragraph_two_approval_iff (f : SupremeCourtApprovedMitigationFacts) :
    art63ParagraphTwoApproval.expected f = .established ↔
      (f.lacksStatutoryMitigatingCircumstances = .established ∧
        f.specialCaseCircumstances = .established ∧
        f.approvedBySupremePeopleCourt = .established) := by
  unfold art63ParagraphTwoApproval
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art63_paragraph_two_approval_negated_iff (f : SupremeCourtApprovedMitigationFacts) :
    art63ParagraphTwoApproval.expected f = .negated ↔
      (f.lacksStatutoryMitigatingCircumstances = .negated ∨
        f.specialCaseCircumstances = .negated ∨
        f.approvedBySupremePeopleCourt = .negated) := by
  unfold art63ParagraphTwoApproval
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art63_paragraph_two_approval_edges :
    art63ParagraphTwoApproval.expected ⟨.established, .established, .established⟩ = .established ∧
    art63ParagraphTwoApproval.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art63ParagraphTwoApproval.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art63ParagraphTwoApproval.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art63ParagraphTwoApproval.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art63ParagraphTwoApproval.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art63ParagraphOneBelowRange.reading.source.provision.article.base,
        art63ParagraphOneBelowRange.reading.source.provision.paragraph),
      (art63ParagraphOneNextRange.reading.source.provision.article.base,
        art63ParagraphOneNextRange.reading.source.provision.paragraph),
      (art63ParagraphTwoApproval.reading.source.provision.article.base,
        art63ParagraphTwoApproval.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(63, "1"), (63, "1"), (63, "2")] := rfl

-- 核对辅助法源条号（同条前半句），防止辅助法源条文错位。
example : art63ParagraphOneNextRange.supporting.map
    (fun s => s.provision.article.base) = [63] := rfl

end CnLaw.Semantics.CriminalMitigatedPunishment

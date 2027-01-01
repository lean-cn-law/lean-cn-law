import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第四十七条：专利权无效宣告的溯及力与返还

现行《中华人民共和国专利法》（`cn_03_003`，2020-10-17 修正，2021-06-01 施行）第四十七条分三款：

第一款：宣告无效的专利权视为自始即不存在。

第二款：宣告专利权无效的决定，对在宣告专利权无效前人民法院作出并已执行的专利侵权的判决、调解书，已经履行或者强制执行的专利侵权纠纷处理决定，以及已经履行的专利实施许可合同和专利权转让合同，不具有追溯力。但是因专利权人的恶意给他人造成的损失，应当给予赔偿。

第三款：依照前款规定不返还专利侵权赔偿金、专利使用费、专利权转让费，明显违反公平原则的，应当全部或者部分返还。

本模块按款及但书分别建模：第1款自始不存在条件规范；第2款前段三项不具有追溯力合取；第2款但书恶意赔偿条件规范；第3款公平原则返还条件规范。
本模块不认定立法缺陷；宣告无效、恶意、公平原则及返还范围，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationRetroactivity

open CnLaw CnLaw.Organization

@[legal_model] structure Paragraph1Facts where
  /-- 专利权被宣告无效。 -/
  patentRightDeclaredInvalid : FactStatus
  /-- 专利权视为自始即不存在。 -/
  deemedNotToExistFromTheBeginning : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47Paragraph1 :
    LegalModel (Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 47 "1"
       "宣告无效的专利权视为自始即不存在。"
     methods := [.literal]
     conclusion := "专利权被宣告无效的，视为自始即不存在；未宣告无效的视为未触发。"
     scopeNote := "只核第47条第1款自始不存在：宣告无效行为及“自始即不存在”的法律效果由外部事实或有权解释核定。"
     externalFacts := ["专利权是否被宣告无效", "是否视为自始即不存在"] },
   fun f =>
     f.patentRightDeclaredInvalid.not.or
       f.deemedNotToExistFromTheBeginning⟩

theorem art47_paragraph1_iff (f : Paragraph1Facts) :
    art47Paragraph1.expected f = .established ↔
      (f.patentRightDeclaredInvalid = .negated ∨
        f.deemedNotToExistFromTheBeginning = .established) := by
  unfold art47Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art47_paragraph1_negated_iff (f : Paragraph1Facts) :
    art47Paragraph1.expected f = .negated ↔
      (f.patentRightDeclaredInvalid = .established ∧
        f.deemedNotToExistFromTheBeginning = .negated) := by
  unfold art47Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art47_paragraph1_edges :
    art47Paragraph1.expected ⟨.negated, .negated⟩ = .established ∧
    art47Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art47Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art47Paragraph1.expected ⟨.undetermined, .established⟩ = .established ∧
    art47Paragraph1.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art47Paragraph1.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2NoRetroactivityFacts where
  /-- 对宣告无效前人民法院作出并已执行的侵权判决、调解书不具有追溯力。 -/
  noRetroactiveEffectOnExecutedCourtJudgmentsAndMediationDocuments : FactStatus
  /-- 对已经履行或者强制执行的侵权纠纷处理决定不具有追溯力。 -/
  noRetroactiveEffectOnPerformedOrEnforcedInfringementDisputeDecisions : FactStatus
  /-- 对已经履行的专利实施许可合同和专利权转让合同不具有追溯力。 -/
  noRetroactiveEffectOnPerformedLicenseAndAssignmentContracts : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47Paragraph2NoRetroactivity :
    LegalModel (Paragraph2NoRetroactivityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 47 "2"
       "宣告专利权无效的决定，对在宣告专利权无效前人民法院作出并已执行的专利侵权的判决、调解书，已经履行或者强制执行的专利侵权纠纷处理决定，以及已经履行的专利实施许可合同和专利权转让合同，不具有追溯力。但是因专利权人的恶意给他人造成的损失，应当给予赔偿。"
     methods := [.literal]
     conclusion := "第47条第2款前段三类事项均不具有追溯力的，不具有追溯力要求成立；任一类具有追溯力的不成立。"
     scopeNote := "只核第47条第2款前段三类不具有追溯力事项：判决调解书、纠纷处理决定及许可转让合同的认定由外部事实或有权解释核定；恶意赔偿但书另由独立模型核验。"
     externalFacts := ["对无效宣告前法院作出并已执行的侵权判决、调解书是否不具有追溯力", "对已履行或强制执行的侵权纠纷处理决定是否不具有追溯力", "对已履行的许可合同和转让合同是否不具有追溯力"] },
   fun f =>
     (f.noRetroactiveEffectOnExecutedCourtJudgmentsAndMediationDocuments.and
        f.noRetroactiveEffectOnPerformedOrEnforcedInfringementDisputeDecisions).and
        f.noRetroactiveEffectOnPerformedLicenseAndAssignmentContracts⟩

theorem art47_paragraph2_no_retroactivity_iff (f : Paragraph2NoRetroactivityFacts) :
    art47Paragraph2NoRetroactivity.expected f = .established ↔
      (f.noRetroactiveEffectOnExecutedCourtJudgmentsAndMediationDocuments = .established ∧
        f.noRetroactiveEffectOnPerformedOrEnforcedInfringementDisputeDecisions = .established ∧
        f.noRetroactiveEffectOnPerformedLicenseAndAssignmentContracts = .established) := by
  unfold art47Paragraph2NoRetroactivity
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art47_paragraph2_no_retroactivity_negated_iff (f : Paragraph2NoRetroactivityFacts) :
    art47Paragraph2NoRetroactivity.expected f = .negated ↔
      (f.noRetroactiveEffectOnExecutedCourtJudgmentsAndMediationDocuments = .negated ∨
        f.noRetroactiveEffectOnPerformedOrEnforcedInfringementDisputeDecisions = .negated ∨
        f.noRetroactiveEffectOnPerformedLicenseAndAssignmentContracts = .negated) := by
  unfold art47Paragraph2NoRetroactivity
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art47_paragraph2_no_retroactivity_edges :
    art47Paragraph2NoRetroactivity.expected ⟨.established, .established, .established⟩ = .established ∧
    art47Paragraph2NoRetroactivity.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art47Paragraph2NoRetroactivity.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art47Paragraph2NoRetroactivity.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art47Paragraph2NoRetroactivity.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph2BadFaithFacts where
  /-- 因专利权人的恶意给他人造成损失。 -/
  patenteeBadFaithCausedLossToOthers : FactStatus
  /-- 应当给予赔偿。 -/
  givesCompensationForLossCausedByPatenteeBadFaith : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47Paragraph2BadFaith :
    LegalModel (Paragraph2BadFaithFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 47 "2"
       "宣告专利权无效的决定，对在宣告专利权无效前人民法院作出并已执行的专利侵权的判决、调解书，已经履行或者强制执行的专利侵权纠纷处理决定，以及已经履行的专利实施许可合同和专利权转让合同，不具有追溯力。但是因专利权人的恶意给他人造成的损失，应当给予赔偿。"
     methods := [.literal]
     conclusion := "因专利权人恶意给他人造成损失的，应当给予赔偿；不存在恶意损失的视为未触发。"
     scopeNote := "只核第47条第2款但书恶意赔偿：恶意、损失及赔偿范围认定由外部事实或有权解释核定；无恶意损失时不触发赔偿要求。"
     externalFacts := ["是否因专利权人的恶意给他人造成损失", "是否应当给予赔偿"] },
   fun f =>
     f.patenteeBadFaithCausedLossToOthers.not.or
       f.givesCompensationForLossCausedByPatenteeBadFaith⟩

theorem art47_paragraph2_bad_faith_iff (f : Paragraph2BadFaithFacts) :
    art47Paragraph2BadFaith.expected f = .established ↔
      (f.patenteeBadFaithCausedLossToOthers = .negated ∨
        f.givesCompensationForLossCausedByPatenteeBadFaith = .established) := by
  unfold art47Paragraph2BadFaith
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art47_paragraph2_bad_faith_negated_iff (f : Paragraph2BadFaithFacts) :
    art47Paragraph2BadFaith.expected f = .negated ↔
      (f.patenteeBadFaithCausedLossToOthers = .established ∧
        f.givesCompensationForLossCausedByPatenteeBadFaith = .negated) := by
  unfold art47Paragraph2BadFaith
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art47_paragraph2_bad_faith_edges :
    art47Paragraph2BadFaith.expected ⟨.negated, .negated⟩ = .established ∧
    art47Paragraph2BadFaith.expected ⟨.established, .established⟩ = .established ∧
    art47Paragraph2BadFaith.expected ⟨.established, .negated⟩ = .negated ∧
    art47Paragraph2BadFaith.expected ⟨.undetermined, .established⟩ = .established ∧
    art47Paragraph2BadFaith.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art47Paragraph2BadFaith.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Paragraph3Facts where
  /-- 依照前款规定不返还赔偿金、使用费、转让费明显违反公平原则。 -/
  notReturningDamagesRoyaltiesOrAssignmentFeesObviouslyViolatesFairnessPrinciple : FactStatus
  /-- 应当全部或者部分返还。 -/
  returnsAllOrPart : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47Paragraph3 :
    LegalModel (Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_003", "2020-10-17"⟩ 47 "3"
       "依照前款规定不返还专利侵权赔偿金、专利使用费、专利权转让费，明显违反公平原则的，应当全部或者部分返还。"
     methods := [.literal]
     conclusion := "不返还赔偿金、使用费、转让费明显违反公平原则的，应当全部或者部分返还；不违反公平原则的视为未触发。"
     scopeNote := "只核第47条第3款公平原则返还：是否明显违反公平原则及全部或部分返还的认定由外部事实或有权解释核定；不违反公平原则时不触发返还要求。"
     externalFacts := ["不返还专利侵权赔偿金、专利使用费、专利权转让费是否明显违反公平原则", "是否全部或者部分返还"] },
   fun f =>
     f.notReturningDamagesRoyaltiesOrAssignmentFeesObviouslyViolatesFairnessPrinciple.not.or
       f.returnsAllOrPart⟩

theorem art47_paragraph3_iff (f : Paragraph3Facts) :
    art47Paragraph3.expected f = .established ↔
      (f.notReturningDamagesRoyaltiesOrAssignmentFeesObviouslyViolatesFairnessPrinciple = .negated ∨
        f.returnsAllOrPart = .established) := by
  unfold art47Paragraph3
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art47_paragraph3_negated_iff (f : Paragraph3Facts) :
    art47Paragraph3.expected f = .negated ↔
      (f.notReturningDamagesRoyaltiesOrAssignmentFeesObviouslyViolatesFairnessPrinciple = .established ∧
        f.returnsAllOrPart = .negated) := by
  unfold art47Paragraph3
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art47_paragraph3_edges :
    art47Paragraph3.expected ⟨.negated, .negated⟩ = .established ∧
    art47Paragraph3.expected ⟨.established, .established⟩ = .established ∧
    art47Paragraph3.expected ⟨.established, .negated⟩ = .negated ∧
    art47Paragraph3.expected ⟨.undetermined, .established⟩ = .established ∧
    art47Paragraph3.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art47Paragraph3.expected ⟨.undetermined, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art47Paragraph1.reading.source.provision.article.base,
        art47Paragraph1.reading.source.provision.paragraph),
     (art47Paragraph2NoRetroactivity.reading.source.provision.article.base,
        art47Paragraph2NoRetroactivity.reading.source.provision.paragraph),
     (art47Paragraph2BadFaith.reading.source.provision.article.base,
        art47Paragraph2BadFaith.reading.source.provision.paragraph),
     (art47Paragraph3.reading.source.provision.article.base,
        art47Paragraph3.reading.source.provision.paragraph)] =
      [(47, "1"), (47, "2"), (47, "2"), (47, "3")] := rfl

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationRetroactivity

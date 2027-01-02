import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百五十二条：附则（施行日期与附件所列决定的废止、保留）

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）附则第四百五十二条：

本法自1997年10月1日起施行。

列于本法附件一的全国人民代表大会常务委员会制定的条例、补充规定和决定，已纳入本法或者已不适用，自本法施行之日起，予以废止。

列于本法附件二的全国人民代表大会常务委员会制定的补充规定和决定予以保留。其中，有关行政处罚和行政措施的规定继续有效；有关刑事责任的规定已纳入本法，自本法施行之日起，适用本法规定。

本模块核验第452条的三项规则（施行日期“自1997年10月1日起施行”为确定日期事实，无输入条件，不在本模型）：
附件一的条例、补充规定和决定：列于附件一 ∧ 已纳入本法或者已不适用 → 自本法施行之日起予以废止；
附件二的决定：列于附件二 → 予以保留；附件二中有关行政处罚和行政措施的规定 → 继续有效；有关刑事责任的规定，已纳入本法，自本法施行之日起 → 适用本法规定。
“已纳入本法或者已不适用”“附件一/附件二所列决定”的具体清单，不在本模型。

本模块不认定立法缺陷。“已纳入本法或者已不适用”“有关行政处罚和行政措施”“有关刑事责任”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSupplementaryProvisions

open CnLaw CnLaw.Organization

/-! ## 一、第452条第二款：附件一所列决定的废止 -/

@[legal_model] structure AttachmentOneFacts where
  /-- 列于本法附件一。 -/
  listedInAttachmentOne : FactStatus
  /-- 已纳入本法或者已不适用。 -/
  incorporatedOrNoLongerApplicable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art452AttachmentOneRepeal :
    LegalModel (AttachmentOneFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 452 "2"
       "列于本法附件一的全国人民代表大会常务委员会制定的条例、补充规定和决定，已纳入本法或者已不适用，自本法施行之日起，予以废止。"
     methods := [.literal]
     conclusion := "列于本法附件一 ∧ 已纳入本法或者已不适用的，第452条第二款自本法施行之日起予以废止；二要件之一不成立的不适用。"
     scopeNote := "只核第452条第二款废止附件一所列决定的两要件：“已纳入本法或者已不适用”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否列于本法附件一，是否已纳入本法或者已不适用。"] },
   fun f => f.listedInAttachmentOne.and f.incorporatedOrNoLongerApplicable⟩

theorem art452_attachment_one_repeal_iff (f : AttachmentOneFacts) :
    art452AttachmentOneRepeal.expected f = .established ↔
      f.listedInAttachmentOne = .established ∧
        f.incorporatedOrNoLongerApplicable = .established := by
  unfold art452AttachmentOneRepeal
  simp only [FactStatus.and_eq_established_iff]

theorem art452_attachment_one_repeal_negated_iff (f : AttachmentOneFacts) :
    art452AttachmentOneRepeal.expected f = .negated ↔
      f.listedInAttachmentOne = .negated ∨
        f.incorporatedOrNoLongerApplicable = .negated := by
  unfold art452AttachmentOneRepeal
  simp only [FactStatus.and_eq_negated_iff]

theorem art452_attachment_one_repeal_edges :
    art452AttachmentOneRepeal.expected ⟨.established, .established⟩ = .established ∧
    art452AttachmentOneRepeal.expected ⟨.negated, .established⟩ = .negated ∧
    art452AttachmentOneRepeal.expected ⟨.established, .negated⟩ = .negated ∧
    art452AttachmentOneRepeal.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第452条第三款：附件二所列决定的保留 -/

@[legal_model] structure AttachmentTwoFacts where
  /-- 列于本法附件二。 -/
  listedInAttachmentTwo : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art452AttachmentTwoRetention :
    LegalModel (AttachmentTwoFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 452 "3"
       "列于本法附件二的全国人民代表大会常务委员会制定的补充规定和决定予以保留。"
     methods := [.literal]
     conclusion := "列于本法附件二的全国人民代表大会常务委员会制定的补充规定和决定，第452条第三款予以保留；否则不适用。"
     scopeNote := "只核第452条第三款附件二所列决定保留的适用对象：“列于本法附件二”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否列于本法附件二。"] },
   fun f => f.listedInAttachmentTwo⟩

theorem art452_attachment_two_retention_iff (f : AttachmentTwoFacts) :
    art452AttachmentTwoRetention.expected f = .established ↔
      f.listedInAttachmentTwo = .established := by
  unfold art452AttachmentTwoRetention
  rfl

theorem art452_attachment_two_retention_negated_iff (f : AttachmentTwoFacts) :
    art452AttachmentTwoRetention.expected f = .negated ↔
      f.listedInAttachmentTwo = .negated := by
  unfold art452AttachmentTwoRetention
  rfl

theorem art452_attachment_two_retention_edges :
    art452AttachmentTwoRetention.expected ⟨.established⟩ = .established ∧
    art452AttachmentTwoRetention.expected ⟨.negated⟩ = .negated ∧
    art452AttachmentTwoRetention.expected ⟨.undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第452条第三款：附件二中行政处罚和行政措施规定继续有效 -/

@[legal_model] structure AttachmentTwoAdministrativeFacts where
  /-- 列于本法附件二。 -/
  listedInAttachmentTwo : FactStatus
  /-- 有关行政处罚和行政措施的规定。 -/
  administrativePenaltyOrMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art452AttachmentTwoAdministrative :
    LegalModel (AttachmentTwoAdministrativeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 452 "3"
       "有关行政处罚和行政措施的规定继续有效"
     methods := [.literal]
     conclusion := "列于本法附件二 ∧ 有关行政处罚和行政措施的规定，第452条第三款继续有效；二要件之一不成立的不适用。"
     scopeNote := "只核第452条第三款“有关行政处罚和行政措施的规定继续有效”的适用：“有关行政处罚和行政措施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否列于本法附件二，是否有关行政处罚和行政措施的规定。"] },
   fun f => f.listedInAttachmentTwo.and f.administrativePenaltyOrMeasures⟩

theorem art452_attachment_two_administrative_iff (f : AttachmentTwoAdministrativeFacts) :
    art452AttachmentTwoAdministrative.expected f = .established ↔
      f.listedInAttachmentTwo = .established ∧
        f.administrativePenaltyOrMeasures = .established := by
  unfold art452AttachmentTwoAdministrative
  simp only [FactStatus.and_eq_established_iff]

theorem art452_attachment_two_administrative_negated_iff (f : AttachmentTwoAdministrativeFacts) :
    art452AttachmentTwoAdministrative.expected f = .negated ↔
      f.listedInAttachmentTwo = .negated ∨
        f.administrativePenaltyOrMeasures = .negated := by
  unfold art452AttachmentTwoAdministrative
  simp only [FactStatus.and_eq_negated_iff]

theorem art452_attachment_two_administrative_edges :
    art452AttachmentTwoAdministrative.expected ⟨.established, .established⟩ = .established ∧
    art452AttachmentTwoAdministrative.expected ⟨.negated, .established⟩ = .negated ∧
    art452AttachmentTwoAdministrative.expected ⟨.established, .negated⟩ = .negated ∧
    art452AttachmentTwoAdministrative.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 四、第452条第三款：附件二中刑事责任规定适用本法 -/

@[legal_model] structure AttachmentTwoCriminalFacts where
  /-- 列于本法附件二。 -/
  listedInAttachmentTwo : FactStatus
  /-- 有关刑事责任的规定已纳入本法。 -/
  criminalLiabilityProvisionsIncluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art452AttachmentTwoCriminal :
    LegalModel (AttachmentTwoCriminalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 452 "3"
       "有关刑事责任的规定已纳入本法，自本法施行之日起，适用本法规定。"
     methods := [.literal]
     conclusion := "列于本法附件二 ∧ 有关刑事责任的规定已纳入本法的，第452条第三款自本法施行之日起适用本法规定；二要件之一不成立的不适用。"
     scopeNote := "只核第452条第三款“有关刑事责任的规定已纳入本法，自本法施行之日起，适用本法规定”的适用：“有关刑事责任”与“已纳入本法”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否列于本法附件二，是否有关刑事责任的规定已纳入本法。"] },
   fun f => f.listedInAttachmentTwo.and f.criminalLiabilityProvisionsIncluded⟩

theorem art452_attachment_two_criminal_iff (f : AttachmentTwoCriminalFacts) :
    art452AttachmentTwoCriminal.expected f = .established ↔
      f.listedInAttachmentTwo = .established ∧
        f.criminalLiabilityProvisionsIncluded = .established := by
  unfold art452AttachmentTwoCriminal
  simp only [FactStatus.and_eq_established_iff]

theorem art452_attachment_two_criminal_negated_iff (f : AttachmentTwoCriminalFacts) :
    art452AttachmentTwoCriminal.expected f = .negated ↔
      f.listedInAttachmentTwo = .negated ∨
        f.criminalLiabilityProvisionsIncluded = .negated := by
  unfold art452AttachmentTwoCriminal
  simp only [FactStatus.and_eq_negated_iff]

theorem art452_attachment_two_criminal_edges :
    art452AttachmentTwoCriminal.expected ⟨.established, .established⟩ = .established ∧
    art452AttachmentTwoCriminal.expected ⟨.negated, .established⟩ = .negated ∧
    art452AttachmentTwoCriminal.expected ⟨.established, .negated⟩ = .negated ∧
    art452AttachmentTwoCriminal.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art452AttachmentOneRepeal.reading.source.provision.article.base,
        art452AttachmentOneRepeal.reading.source.provision.paragraph),
      (art452AttachmentTwoRetention.reading.source.provision.article.base,
        art452AttachmentTwoRetention.reading.source.provision.paragraph),
      (art452AttachmentTwoAdministrative.reading.source.provision.article.base,
        art452AttachmentTwoAdministrative.reading.source.provision.paragraph),
      (art452AttachmentTwoCriminal.reading.source.provision.article.base,
        art452AttachmentTwoCriminal.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(452, "2"), (452, "3"), (452, "3"), (452, "3")] := rfl

end CnLaw.Semantics.CriminalSupplementaryProvisions

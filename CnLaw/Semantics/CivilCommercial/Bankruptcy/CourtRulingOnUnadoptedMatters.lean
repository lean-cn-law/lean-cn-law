import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业破产法》第六十五条：债权人会议未通过事项的法院裁定

现行《中华人民共和国企业破产法》（`cn_03_020`，2006-08-27 通过，2007-06-01 施行）第六十五条：

本法第六十一条第一款第八项、第九项所列事项，经债权人会议表决未通过的，由人民法院裁定。

本法第六十一条第一款第十项所列事项，经债权人会议二次表决仍未通过的，由人民法院裁定。

对前两款规定的裁定，人民法院可以在债权人会议上宣布或者另行通知债权人。

本模块分三款核验第65条：
- 第1款：第61条第1款第八、九项事项表决未通过 ∧ 由人民法院裁定。
- 第2款：第61条第1款第十项事项二次表决仍未通过 ∧ 由人民法院裁定。
- 第3款：前两款裁定 ∧ 人民法院在债权人会议上宣布或者另行通知债权人。
-/

namespace CnLaw.Semantics.Bankruptcy.CourtRulingOnUnadoptedMatters

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 65, "1"⟩
  quotation := "本法第六十一条第一款第八项、第九项所列事项，经债权人会议表决未通过的，由人民法院裁定。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 65, "2"⟩
  quotation := "本法第六十一条第一款第十项所列事项，经债权人会议二次表决仍未通过的，由人民法院裁定。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 65, "3"⟩
  quotation := "对前两款规定的裁定，人民法院可以在债权人会议上宣布或者另行通知债权人。"

@[legal_model] structure UnadoptedItems89Facts where
  /-- 第61条第1款第八项、第九项所列事项经债权人会议表决未通过。 -/
  items89FailedVoteAtCreditorsMeeting : FactStatus
  /-- 由人民法院裁定。 -/
  courtRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65UnadoptedItems89 :
    LegalModel (UnadoptedItems89Facts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "第61条第1款第八项、第九项事项表决未通过 ∧ 人民法院裁定的，第65条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第65条第1款两要件：相关事项未通过与法院裁定的认定由外部事实或有权解释核定。"
     externalFacts := ["是否第61条第1款第八项、第九项所列事项经债权人会议表决未通过，是否由人民法院裁定。"] },
   fun f =>
     f.items89FailedVoteAtCreditorsMeeting.and f.courtRules⟩

theorem art65_unadopted_items89_iff (f : UnadoptedItems89Facts) :
    art65UnadoptedItems89.expected f = .established ↔
      (f.items89FailedVoteAtCreditorsMeeting = .established ∧ f.courtRules = .established) := by
  unfold art65UnadoptedItems89
  simp only [FactStatus.and_eq_established_iff]

theorem art65_unadopted_items89_negated_iff (f : UnadoptedItems89Facts) :
    art65UnadoptedItems89.expected f = .negated ↔
      (f.items89FailedVoteAtCreditorsMeeting = .negated ∨ f.courtRules = .negated) := by
  unfold art65UnadoptedItems89
  simp only [FactStatus.and_eq_negated_iff]

theorem art65_unadopted_items89_edges :
    art65UnadoptedItems89.expected ⟨.established, .established⟩ = .established ∧
    art65UnadoptedItems89.expected ⟨.negated, .established⟩ = .negated ∧
    art65UnadoptedItems89.expected ⟨.established, .negated⟩ = .negated ∧
    art65UnadoptedItems89.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure UnadoptedItem10Facts where
  /-- 第61条第1款第十项所列事项经债权人会议二次表决仍未通过。 -/
  item10FailedSecondVoteAtCreditorsMeeting : FactStatus
  /-- 由人民法院裁定。 -/
  courtRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65UnadoptedItem10 :
    LegalModel (UnadoptedItem10Facts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "第61条第1款第十项事项二次表决仍未通过 ∧ 人民法院裁定的，第65条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第65条第2款两要件：第十项事项二次表决未通过与法院裁定的认定由外部事实或有权解释核定。"
     externalFacts := ["是否第61条第1款第十项所列事项经债权人会议二次表决仍未通过，是否由人民法院裁定。"] },
   fun f =>
     f.item10FailedSecondVoteAtCreditorsMeeting.and f.courtRules⟩

theorem art65_unadopted_item10_iff (f : UnadoptedItem10Facts) :
    art65UnadoptedItem10.expected f = .established ↔
      (f.item10FailedSecondVoteAtCreditorsMeeting = .established ∧ f.courtRules = .established) := by
  unfold art65UnadoptedItem10
  simp only [FactStatus.and_eq_established_iff]

theorem art65_unadopted_item10_negated_iff (f : UnadoptedItem10Facts) :
    art65UnadoptedItem10.expected f = .negated ↔
      (f.item10FailedSecondVoteAtCreditorsMeeting = .negated ∨ f.courtRules = .negated) := by
  unfold art65UnadoptedItem10
  simp only [FactStatus.and_eq_negated_iff]

theorem art65_unadopted_item10_edges :
    art65UnadoptedItem10.expected ⟨.established, .established⟩ = .established ∧
    art65UnadoptedItem10.expected ⟨.negated, .established⟩ = .negated ∧
    art65UnadoptedItem10.expected ⟨.established, .negated⟩ = .negated ∧
    art65UnadoptedItem10.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure RulingNoticeFacts where
  /-- 前两款规定的裁定已作出。 -/
  rulingUnderPrecedingParagraphs : FactStatus
  /-- 人民法院在债权人会议上宣布或者另行通知债权人。 -/
  courtAnnouncesAtMeetingOrNotifiesCreditorsSeparately : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65RulingNotice :
    LegalModel (RulingNoticeFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "前两款裁定 ∧ 人民法院在债权人会议上宣布或者另行通知债权人的，第65条第3款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第65条第3款两要件：裁定与宣布或通知方式的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于前两款规定的裁定，是否在债权人会议上宣布或者另行通知债权人。"] },
   fun f =>
     f.rulingUnderPrecedingParagraphs.and
       f.courtAnnouncesAtMeetingOrNotifiesCreditorsSeparately⟩

theorem art65_ruling_notice_iff (f : RulingNoticeFacts) :
    art65RulingNotice.expected f = .established ↔
      (f.rulingUnderPrecedingParagraphs = .established ∧
        f.courtAnnouncesAtMeetingOrNotifiesCreditorsSeparately = .established) := by
  unfold art65RulingNotice
  simp only [FactStatus.and_eq_established_iff]

theorem art65_ruling_notice_negated_iff (f : RulingNoticeFacts) :
    art65RulingNotice.expected f = .negated ↔
      (f.rulingUnderPrecedingParagraphs = .negated ∨
        f.courtAnnouncesAtMeetingOrNotifiesCreditorsSeparately = .negated) := by
  unfold art65RulingNotice
  simp only [FactStatus.and_eq_negated_iff]

theorem art65_ruling_notice_edges :
    art65RulingNotice.expected ⟨.established, .established⟩ = .established ∧
    art65RulingNotice.expected ⟨.negated, .established⟩ = .negated ∧
    art65RulingNotice.expected ⟨.established, .negated⟩ = .negated ∧
    art65RulingNotice.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art65UnadoptedItems89.reading.source.provision.article.base,
        art65UnadoptedItems89.reading.source.provision.paragraph),
     (art65UnadoptedItem10.reading.source.provision.article.base,
        art65UnadoptedItem10.reading.source.provision.paragraph),
     (art65RulingNotice.reading.source.provision.article.base,
        art65RulingNotice.reading.source.provision.paragraph)] =
      [(65, "1"), (65, "2"), (65, "3")] := rfl

end CnLaw.Semantics.Bankruptcy.CourtRulingOnUnadoptedMatters

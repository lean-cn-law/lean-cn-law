import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第六十二条：人民检察院的纠正意见、检察建议与书面回复

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第六十二条：

人民检察院发现社区矫正工作违反法律规定的，应当依法提出纠正意见、检察建议。有关单位应当将采纳纠正意见、检察建议的情况书面回复人民检察院，没有采纳的应当说明理由。

本模块核验第62条的两组要件：
检察监督：人民检察院发现社区矫正工作违反法律规定 ∧ 依法提出纠正意见、检察建议 → 第62条第一句要求成立；
书面回复：有关单位收到纠正意见、检察建议 ∧ 将采纳情况书面回复人民检察院 ∧ 没有采纳的说明理由 → 第62条第二句要求成立。
“社区矫正工作违反法律规定”“纠正意见、检察建议”“采纳情况”“书面回复”“说明理由”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.ProcuratorialSupervision

open CnLaw CnLaw.Organization

/-! ## 一、第62条第一句：发现违法提出纠正意见、检察建议 -/

@[legal_model] structure ProcuratorateSupervisionFacts where
  /-- 人民检察院发现社区矫正工作违反法律规定。 -/
  findsCommunityCorrectionWorkViolatesLaw : FactStatus
  /-- 依法提出纠正意见、检察建议。 -/
  proposesCorrectiveOpinionsOrSuggestions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62ProcuratorateSupervision :
    LegalModel (ProcuratorateSupervisionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 62 "1"
       "人民检察院发现社区矫正工作违反法律规定的，应当依法提出纠正意见、检察建议。"
     methods := [.literal]
     conclusion := "人民检察院发现社区矫正工作违反法律规定 ∧ 依法提出纠正意见、检察建议的，第62条第一句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第62条第一句检察监督的二要件：“社区矫正工作违反法律规定”“纠正意见、检察建议”的认定由外部事实或有权解释核定。"
     externalFacts := ["人民检察院是否发现社区矫正工作违反法律规定，是否依法提出纠正意见、检察建议。"] },
   fun f =>
     f.findsCommunityCorrectionWorkViolatesLaw.and
       f.proposesCorrectiveOpinionsOrSuggestions⟩

theorem art62_procuratorate_supervision_iff (f : ProcuratorateSupervisionFacts) :
    art62ProcuratorateSupervision.expected f = .established ↔
      (f.findsCommunityCorrectionWorkViolatesLaw = .established ∧
        f.proposesCorrectiveOpinionsOrSuggestions = .established) := by
  unfold art62ProcuratorateSupervision
  simp only [FactStatus.and_eq_established_iff]

theorem art62_procuratorate_supervision_negated_iff (f : ProcuratorateSupervisionFacts) :
    art62ProcuratorateSupervision.expected f = .negated ↔
      (f.findsCommunityCorrectionWorkViolatesLaw = .negated ∨
        f.proposesCorrectiveOpinionsOrSuggestions = .negated) := by
  unfold art62ProcuratorateSupervision
  simp only [FactStatus.and_eq_negated_iff]

theorem art62_procuratorate_supervision_edges :
    art62ProcuratorateSupervision.expected ⟨.established, .established⟩ = .established ∧
    art62ProcuratorateSupervision.expected ⟨.negated, .established⟩ = .negated ∧
    art62ProcuratorateSupervision.expected ⟨.established, .negated⟩ = .negated ∧
    art62ProcuratorateSupervision.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第62条第二句：书面回复采纳情况及未采纳说明理由 -/

@[legal_model] structure WrittenReplyFacts where
  /-- 有关单位收到纠正意见、检察建议。 -/
  receivedCorrectiveOpinionsOrSuggestions : FactStatus
  /-- 将采纳情况书面回复人民检察院。 -/
  repliesInWritingOnAdoption : FactStatus
  /-- 没有采纳的说明理由。 -/
  explainsReasonsIfNotAdopted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art62WrittenReply :
    LegalModel (WrittenReplyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 62 "1"
       "有关单位应当将采纳纠正意见、检察建议的情况书面回复人民检察院，没有采纳的应当说明理由。"
     methods := [.literal]
     conclusion := "有关单位收到纠正意见、检察建议 ∧ 将采纳情况书面回复人民检察院 ∧ 没有采纳的说明理由的，第62条第二句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第62条第二句书面回复的三要件：“采纳情况”“书面回复”“没有采纳的说明理由”的认定由外部事实或有权解释核定。"
     externalFacts := ["有关单位是否收到纠正意见、检察建议，是否将采纳情况书面回复人民检察院，没有采纳的是否说明理由。"] },
   fun f =>
     (f.receivedCorrectiveOpinionsOrSuggestions.and f.repliesInWritingOnAdoption).and
       f.explainsReasonsIfNotAdopted⟩

theorem art62_written_reply_iff (f : WrittenReplyFacts) :
    art62WrittenReply.expected f = .established ↔
      (f.receivedCorrectiveOpinionsOrSuggestions = .established ∧
        f.repliesInWritingOnAdoption = .established ∧
        f.explainsReasonsIfNotAdopted = .established) := by
  unfold art62WrittenReply
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art62_written_reply_negated_iff (f : WrittenReplyFacts) :
    art62WrittenReply.expected f = .negated ↔
      (f.receivedCorrectiveOpinionsOrSuggestions = .negated ∨
        f.repliesInWritingOnAdoption = .negated ∨
        f.explainsReasonsIfNotAdopted = .negated) := by
  unfold art62WrittenReply
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art62_written_reply_edges :
    art62WrittenReply.expected ⟨.established, .established, .established⟩ = .established ∧
    art62WrittenReply.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art62WrittenReply.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art62WrittenReply.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art62WrittenReply.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art62ProcuratorateSupervision.reading.source.provision.article.base,
        art62ProcuratorateSupervision.reading.source.provision.paragraph),
      (art62WrittenReply.reading.source.provision.article.base,
        art62WrittenReply.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(62, "1"), (62, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.ProcuratorialSupervision

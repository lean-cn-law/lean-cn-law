import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第三十二条：就调解协议履行或内容发生争议的起诉权

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第三十二条：

经人民调解委员会调解达成调解协议后，当事人之间就调解协议的履行或者调解协议的内容发生争议的，一方当事人可以向人民法院提起诉讼。

本模块核验第32条：当事人之间就调解协议履行或内容发生争议 → 一方当事人可以向人民法院提起诉讼（条件式）。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.LawsuitOnAgreementDispute

open CnLaw CnLaw.Organization

@[legal_model] structure LawsuitOnAgreementDisputeFacts where
  /-- 当事人之间就调解协议的履行或者调解协议的内容发生争议。 -/
  disputeOverAgreementPerformanceOrContent : FactStatus
  /-- 一方当事人可以向人民法院提起诉讼。 -/
  eitherPartyMayFileLawsuitInPeopleCourt : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32LawsuitOnAgreementDispute :
    LegalModel (LawsuitOnAgreementDisputeFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 32 "1"
       "经人民调解委员会调解达成调解协议后，当事人之间就调解协议的履行或者调解协议的内容发生争议的，一方当事人可以向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "当事人之间未就调解协议履行或内容发生争议 ∨ 一方当事人可以向人民法院提起诉讼的，第32条要求成立；发生争议而不得起诉的不成立。"
     scopeNote := "只核第32条条件式：履行或内容争议及起诉权的认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["当事人之间是否就调解协议履行或者内容发生争议，一方当事人是否可以向人民法院提起诉讼。"] },
   fun f =>
     f.disputeOverAgreementPerformanceOrContent.not.or
       f.eitherPartyMayFileLawsuitInPeopleCourt⟩

theorem art32_lawsuit_on_agreement_dispute_iff (f : LawsuitOnAgreementDisputeFacts) :
    art32LawsuitOnAgreementDispute.expected f = .established ↔
      (f.disputeOverAgreementPerformanceOrContent = .negated ∨
        f.eitherPartyMayFileLawsuitInPeopleCourt = .established) := by
  unfold art32LawsuitOnAgreementDispute
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art32_lawsuit_on_agreement_dispute_negated_iff (f : LawsuitOnAgreementDisputeFacts) :
    art32LawsuitOnAgreementDispute.expected f = .negated ↔
      (f.disputeOverAgreementPerformanceOrContent = .established ∧
        f.eitherPartyMayFileLawsuitInPeopleCourt = .negated) := by
  unfold art32LawsuitOnAgreementDispute
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art32_lawsuit_on_agreement_dispute_edges :
    art32LawsuitOnAgreementDispute.expected ⟨.negated, .negated⟩ = .established ∧
    art32LawsuitOnAgreementDispute.expected ⟨.established, .established⟩ = .established ∧
    art32LawsuitOnAgreementDispute.expected ⟨.established, .negated⟩ = .negated ∧
    art32LawsuitOnAgreementDispute.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art32LawsuitOnAgreementDispute.reading.source.provision.article.base,
        art32LawsuitOnAgreementDispute.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(32, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.LawsuitOnAgreementDispute

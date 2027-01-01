import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第三十条：口头调解协议生效时间

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第三十条：

口头调解协议自各方当事人达成协议之日起生效。

本模块核验第30条：口头调解协议自各方当事人达成协议之日起生效 → 第30条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.OralAgreementEffectiveness

open CnLaw CnLaw.Organization

@[legal_model] structure OralAgreementEffectivenessFacts where
  /-- 口头调解协议自各方当事人达成协议之日起生效。 -/
  oralMediationAgreementEffectiveFromDateAllPartiesReachAgreement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30OralAgreementEffectiveness :
    LegalModel (OralAgreementEffectivenessFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 30 "1"
       "口头调解协议自各方当事人达成协议之日起生效。"
     methods := [.literal]
     conclusion := "口头调解协议自各方当事人达成协议之日起生效的，第30条要求成立；否则不成立。"
     scopeNote := "只核第30条：口头调解协议、各方达成协议之日及生效时点的认定由外部事实或有权解释核定。"
     externalFacts := ["口头调解协议是否自各方当事人达成协议之日起生效。"] },
   fun f => f.oralMediationAgreementEffectiveFromDateAllPartiesReachAgreement⟩

theorem art30_oral_agreement_effectiveness_iff (f : OralAgreementEffectivenessFacts) :
    art30OralAgreementEffectiveness.expected f = .established ↔
      f.oralMediationAgreementEffectiveFromDateAllPartiesReachAgreement = .established := by
  unfold art30OralAgreementEffectiveness
  rfl

theorem art30_oral_agreement_effectiveness_negated_iff (f : OralAgreementEffectivenessFacts) :
    art30OralAgreementEffectiveness.expected f = .negated ↔
      f.oralMediationAgreementEffectiveFromDateAllPartiesReachAgreement = .negated := by
  unfold art30OralAgreementEffectiveness
  rfl

theorem art30_oral_agreement_effectiveness_edges :
    art30OralAgreementEffectiveness.expected ⟨.established⟩ = .established ∧
    art30OralAgreementEffectiveness.expected ⟨.negated⟩ = .negated ∧
    art30OralAgreementEffectiveness.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art30OralAgreementEffectiveness.reading.source.provision.article.base,
        art30OralAgreementEffectiveness.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(30, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.OralAgreementEffectiveness

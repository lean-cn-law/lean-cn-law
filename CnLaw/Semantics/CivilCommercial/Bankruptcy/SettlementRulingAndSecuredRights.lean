import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业破产法》第九十六条：和解裁定、公告与担保权行使

现行《中华人民共和国企业破产法》（`cn_03_020`，2006-08-27 通过，2007-06-01 施行）第九十六条：

人民法院经审查认为和解申请符合本法规定的，应当裁定和解，予以公告，并召集债权人会议讨论和解协议草案。

对债务人的特定财产享有担保权的权利人，自人民法院裁定和解之日起可以行使权利。

本模块分两款核验第96条：
- 第1款：法院审查认为和解申请符合本法 ∧ 裁定和解 ∧ 予以公告 ∧ 召集债权人会议讨论和解协议草案。
- 第2款：对债务人特定财产享有担保权的权利人 ∧ 自裁定和解之日起可以行使权利。
-/

namespace CnLaw.Semantics.Bankruptcy.SettlementRulingAndSecuredRights

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 96, "1"⟩
  quotation := "人民法院经审查认为和解申请符合本法规定的，应当裁定和解，予以公告，并召集债权人会议讨论和解协议草案。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 96, "2"⟩
  quotation := "对债务人的特定财产享有担保权的权利人，自人民法院裁定和解之日起可以行使权利。"

@[legal_model] structure SettlementRulingFacts where
  /-- 人民法院经审查认为和解申请符合本法规定。 -/
  courtFindsSettlementApplicationConformsToLaw : FactStatus
  /-- 裁定和解。 -/
  rulesSettlement : FactStatus
  /-- 予以公告。 -/
  makesPublicAnnouncement : FactStatus
  /-- 并召集债权人会议讨论和解协议草案。 -/
  convenesCreditorsMeetingToDiscussDraft : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art96SettlementRuling :
    LegalModel (SettlementRulingFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "和解申请符合本法 ∧ 裁定和解 ∧ 公告 ∧ 召集债权人会议讨论和解协议草案的，第96条第1款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第96条第1款四要件：申请符合性、裁定、公告与会议的认定由外部事实或有权解释核定。"
     externalFacts := ["是否和解申请符合本法，是否裁定和解，是否予以公告，是否召集债权人会议讨论和解协议草案。"] },
   fun f =>
     ((f.courtFindsSettlementApplicationConformsToLaw.and
        f.rulesSettlement).and
        f.makesPublicAnnouncement).and
        f.convenesCreditorsMeetingToDiscussDraft⟩

theorem art96_settlement_ruling_iff (f : SettlementRulingFacts) :
    art96SettlementRuling.expected f = .established ↔
      (f.courtFindsSettlementApplicationConformsToLaw = .established ∧
        f.rulesSettlement = .established ∧
        f.makesPublicAnnouncement = .established ∧
        f.convenesCreditorsMeetingToDiscussDraft = .established) := by
  unfold art96SettlementRuling
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art96_settlement_ruling_negated_iff (f : SettlementRulingFacts) :
    art96SettlementRuling.expected f = .negated ↔
      (f.courtFindsSettlementApplicationConformsToLaw = .negated ∨
        f.rulesSettlement = .negated ∨
        f.makesPublicAnnouncement = .negated ∨
        f.convenesCreditorsMeetingToDiscussDraft = .negated) := by
  unfold art96SettlementRuling
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art96_settlement_ruling_edges :
    art96SettlementRuling.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art96SettlementRuling.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art96SettlementRuling.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art96SettlementRuling.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art96SettlementRuling.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art96SettlementRuling.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure SecuredRightsDuringSettlementFacts where
  /-- 对债务人的特定财产享有担保权的权利人。 -/
  holderOfSecurityRightOverSpecificProperty : FactStatus
  /-- 自人民法院裁定和解之日起可以行使权利。 -/
  mayExerciseRightsFromSettlementRulingDate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art96SecuredRights :
    LegalModel (SecuredRightsDuringSettlementFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "对债务人特定财产享有担保权的权利人 ∧ 自裁定和解之日起可以行使权利的，第96条第2款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第96条第2款两要件：担保权人与自裁定和解之日起行使权利的认定由外部事实或有权解释核定。"
     externalFacts := ["是否对债务人的特定财产享有担保权的权利人，是否自人民法院裁定和解之日起可以行使权利。"] },
   fun f =>
     f.holderOfSecurityRightOverSpecificProperty.and
       f.mayExerciseRightsFromSettlementRulingDate⟩

theorem art96_secured_rights_iff (f : SecuredRightsDuringSettlementFacts) :
    art96SecuredRights.expected f = .established ↔
      (f.holderOfSecurityRightOverSpecificProperty = .established ∧
        f.mayExerciseRightsFromSettlementRulingDate = .established) := by
  unfold art96SecuredRights
  simp only [FactStatus.and_eq_established_iff]

theorem art96_secured_rights_negated_iff (f : SecuredRightsDuringSettlementFacts) :
    art96SecuredRights.expected f = .negated ↔
      (f.holderOfSecurityRightOverSpecificProperty = .negated ∨
        f.mayExerciseRightsFromSettlementRulingDate = .negated) := by
  unfold art96SecuredRights
  simp only [FactStatus.and_eq_negated_iff]

theorem art96_secured_rights_edges :
    art96SecuredRights.expected ⟨.established, .established⟩ = .established ∧
    art96SecuredRights.expected ⟨.negated, .established⟩ = .negated ∧
    art96SecuredRights.expected ⟨.established, .negated⟩ = .negated ∧
    art96SecuredRights.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art96SettlementRuling.reading.source.provision.article.base,
        art96SettlementRuling.reading.source.provision.paragraph),
     (art96SecuredRights.reading.source.provision.article.base,
        art96SecuredRights.reading.source.provision.paragraph)] =
      [(96, "1"), (96, "2")] := rfl

end CnLaw.Semantics.Bankruptcy.SettlementRulingAndSecuredRights

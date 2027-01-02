import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第三十四条：合法权益保障与申诉、控告、检举

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第三十四条：

开展社区矫正工作，应当保障社区矫正对象的合法权益。社区矫正的措施和方法应当避免对社区矫正对象的正常工作和生活造成不必要的影响；非依法律规定，不得限制或者变相限制社区矫正对象的人身自由。

社区矫正对象认为其合法权益受到侵害的，有权向人民检察院或者有关机关申诉、控告和检举。受理机关应当及时办理，并将办理结果告知申诉人、控告人和检举人。

本模块核验第34条的三组要件：
权益保障：保障社区矫正对象的合法权益 ∧ 措施和方法避免对正常工作和生活造成不必要的影响 ∧ 非依法律规定不得限制或者变相限制人身自由 → 第34条第一款要求成立；
申诉权利：认为合法权益受到侵害 ∧ 向人民检察院或者有关机关申诉、控告和检举 → 第34条第二款申诉权成立；
办理告知：受理机关及时办理 ∧ 将办理结果告知申诉人、控告人和检举人 → 第34条第二款办理告知义务成立。
“合法权益”“不必要的”“非依法律规定”“变相限制人身自由”“认为其合法权益受到侵害”“及时办理”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.RightsRemedy

open CnLaw CnLaw.Organization

/-! ## 一、第34条第一款：合法权益保障与限制自由边界 -/

@[legal_model] structure RightsProtectionFacts where
  /-- 保障社区矫正对象的合法权益。 -/
  protectsLawfulRights : FactStatus
  /-- 措施和方法避免对正常工作和生活造成不必要的影响。 -/
  avoidsUnnecessaryImpact : FactStatus
  /-- 非依法律规定，不得限制或者变相限制人身自由。 -/
  noLibertyRestrictionWithoutLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34RightsProtection :
    LegalModel (RightsProtectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 34 "1"
       "开展社区矫正工作，应当保障社区矫正对象的合法权益。社区矫正的措施和方法应当避免对社区矫正对象的正常工作和生活造成不必要的影响；非依法律规定，不得限制或者变相限制社区矫正对象的人身自由。"
     methods := [.literal]
     conclusion := "保障合法权益 ∧ 避免对正常工作和生活造成不必要的影响 ∧ 非依法律规定不得限制或者变相限制人身自由的，第34条第一款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第34条第一款的三要件：“合法权益”“不必要的”“非依法律规定”“变相限制人身自由”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否保障社区矫正对象的合法权益，是否避免对正常工作和生活造成不必要的影响，非依法律规定是否限制或者变相限制人身自由。"] },
   fun f =>
     (f.protectsLawfulRights.and f.avoidsUnnecessaryImpact).and
       f.noLibertyRestrictionWithoutLaw⟩

theorem art34_rights_protection_iff (f : RightsProtectionFacts) :
    art34RightsProtection.expected f = .established ↔
      (f.protectsLawfulRights = .established ∧
        f.avoidsUnnecessaryImpact = .established ∧
        f.noLibertyRestrictionWithoutLaw = .established) := by
  unfold art34RightsProtection
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art34_rights_protection_negated_iff (f : RightsProtectionFacts) :
    art34RightsProtection.expected f = .negated ↔
      (f.protectsLawfulRights = .negated ∨
        f.avoidsUnnecessaryImpact = .negated ∨
        f.noLibertyRestrictionWithoutLaw = .negated) := by
  unfold art34RightsProtection
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art34_rights_protection_edges :
    art34RightsProtection.expected ⟨.established, .established, .established⟩ = .established ∧
    art34RightsProtection.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art34RightsProtection.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art34RightsProtection.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art34RightsProtection.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第34条第二款：申诉、控告、检举权 -/

@[legal_model] structure ComplaintRightFacts where
  /-- 认为其合法权益受到侵害。 -/
  believesRightsInfringed : FactStatus
  /-- 向人民检察院或者有关机关申诉、控告和检举。 -/
  complainsToProcuratorateOrAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34ComplaintRight :
    LegalModel (ComplaintRightFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 34 "2"
       "社区矫正对象认为其合法权益受到侵害的，有权向人民检察院或者有关机关申诉、控告和检举。"
     methods := [.literal]
     conclusion := "认为其合法权益受到侵害 ∧ 向人民检察院或者有关机关申诉、控告和检举的，第34条第二款申诉权成立；二要件之一不成立的不成立。"
     scopeNote := "只核第34条第二款“认为其合法权益受到侵害的，有权向人民检察院或者有关机关申诉、控告和检举”的二要件：“认为其合法权益受到侵害”“人民检察院或者有关机关”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否认为其合法权益受到侵害，是否向人民检察院或者有关机关申诉、控告和检举。"] },
   fun f =>
     f.believesRightsInfringed.and f.complainsToProcuratorateOrAuthority⟩

theorem art34_complaint_right_iff (f : ComplaintRightFacts) :
    art34ComplaintRight.expected f = .established ↔
      (f.believesRightsInfringed = .established ∧
        f.complainsToProcuratorateOrAuthority = .established) := by
  unfold art34ComplaintRight
  simp only [FactStatus.and_eq_established_iff]

theorem art34_complaint_right_negated_iff (f : ComplaintRightFacts) :
    art34ComplaintRight.expected f = .negated ↔
      (f.believesRightsInfringed = .negated ∨
        f.complainsToProcuratorateOrAuthority = .negated) := by
  unfold art34ComplaintRight
  simp only [FactStatus.and_eq_negated_iff]

theorem art34_complaint_right_edges :
    art34ComplaintRight.expected ⟨.established, .established⟩ = .established ∧
    art34ComplaintRight.expected ⟨.negated, .established⟩ = .negated ∧
    art34ComplaintRight.expected ⟨.established, .negated⟩ = .negated ∧
    art34ComplaintRight.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第34条第二款：及时办理并告知结果 -/

@[legal_model] structure HandlingAndNoticeFacts where
  /-- 受理机关及时办理。 -/
  handlesTimely : FactStatus
  /-- 将办理结果告知申诉人、控告人和检举人。 -/
  informsComplainantOfResult : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34HandlingAndNotice :
    LegalModel (HandlingAndNoticeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 34 "2"
       "受理机关应当及时办理，并将办理结果告知申诉人、控告人和检举人。"
     methods := [.literal]
     conclusion := "受理机关及时办理 ∧ 将办理结果告知申诉人、控告人和检举人的，第34条第二款办理告知义务成立；二要件之一不成立的不成立。"
     scopeNote := "只核第34条第二款“受理机关应当及时办理，并将办理结果告知申诉人、控告人和检举人”的二要件：“及时”的认定由外部事实或有权解释核定。"
     externalFacts := ["受理机关是否及时办理，是否将办理结果告知申诉人、控告人和检举人。"] },
   fun f => f.handlesTimely.and f.informsComplainantOfResult⟩

theorem art34_handling_and_notice_iff (f : HandlingAndNoticeFacts) :
    art34HandlingAndNotice.expected f = .established ↔
      (f.handlesTimely = .established ∧
        f.informsComplainantOfResult = .established) := by
  unfold art34HandlingAndNotice
  simp only [FactStatus.and_eq_established_iff]

theorem art34_handling_and_notice_negated_iff (f : HandlingAndNoticeFacts) :
    art34HandlingAndNotice.expected f = .negated ↔
      (f.handlesTimely = .negated ∨
        f.informsComplainantOfResult = .negated) := by
  unfold art34HandlingAndNotice
  simp only [FactStatus.and_eq_negated_iff]

theorem art34_handling_and_notice_edges :
    art34HandlingAndNotice.expected ⟨.established, .established⟩ = .established ∧
    art34HandlingAndNotice.expected ⟨.negated, .established⟩ = .negated ∧
    art34HandlingAndNotice.expected ⟨.established, .negated⟩ = .negated ∧
    art34HandlingAndNotice.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art34RightsProtection.reading.source.provision.article.base,
        art34RightsProtection.reading.source.provision.paragraph),
      (art34ComplaintRight.reading.source.provision.article.base,
        art34ComplaintRight.reading.source.provision.paragraph),
      (art34HandlingAndNotice.reading.source.provision.article.base,
        art34HandlingAndNotice.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(34, "1"), (34, "2"), (34, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.RightsRemedy

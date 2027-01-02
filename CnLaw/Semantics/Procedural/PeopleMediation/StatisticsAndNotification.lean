import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第十条：县级司法行政部门统计与通报

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第十条：

县级人民政府司法行政部门应当对本行政区域内人民调解委员会的设立情况进行统计，并且将人民调解委员会以及人员组成和调整情况及时通报所在地基层人民法院。

本模块核验第10条：县级司法行政部门统计本行政区域人民调解委员会设立情况 ∧ 及时通报所在地基层人民法院委员会及人员组成调整情况 → 第10条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.StatisticsAndNotification

open CnLaw CnLaw.Organization

@[legal_model] structure StatisticsAndNotificationFacts where
  /-- 县级人民政府司法行政部门对本行政区域内人民调解委员会设立情况进行统计。 -/
  countyJudicialAdministrationStatisticsOnEstablishment : FactStatus
  /-- 将人民调解委员会以及人员组成和调整情况及时通报所在地基层人民法院。 -/
  timelyNotificationToBasicCourtOfCompositionAndAdjustments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10StatisticsAndNotification :
    LegalModel (StatisticsAndNotificationFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 10 "1"
       "县级人民政府司法行政部门应当对本行政区域内人民调解委员会的设立情况进行统计，并且将人民调解委员会以及人员组成和调整情况及时通报所在地基层人民法院。"
     methods := [.literal]
     conclusion := "县级司法行政部门统计本行政区域人民调解委员会设立情况 ∧ 及时通报所在地基层人民法院委员会及人员组成调整情况的，第10条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第10条两要件：统计范围及及时通报范围的认定由外部事实或有权解释核定。"
     externalFacts := ["县级人民政府司法行政部门是否对本行政区域内人民调解委员会设立情况进行统计，是否将人民调解委员会以及人员组成和调整情况及时通报所在地基层人民法院。"] },
   fun f =>
     f.countyJudicialAdministrationStatisticsOnEstablishment.and
       f.timelyNotificationToBasicCourtOfCompositionAndAdjustments⟩

theorem art10_statistics_and_notification_iff (f : StatisticsAndNotificationFacts) :
    art10StatisticsAndNotification.expected f = .established ↔
      (f.countyJudicialAdministrationStatisticsOnEstablishment = .established ∧
        f.timelyNotificationToBasicCourtOfCompositionAndAdjustments = .established) := by
  unfold art10StatisticsAndNotification
  simp only [FactStatus.and_eq_established_iff]

theorem art10_statistics_and_notification_negated_iff (f : StatisticsAndNotificationFacts) :
    art10StatisticsAndNotification.expected f = .negated ↔
      (f.countyJudicialAdministrationStatisticsOnEstablishment = .negated ∨
        f.timelyNotificationToBasicCourtOfCompositionAndAdjustments = .negated) := by
  unfold art10StatisticsAndNotification
  simp only [FactStatus.and_eq_negated_iff]

theorem art10_statistics_and_notification_edges :
    art10StatisticsAndNotification.expected ⟨.established, .established⟩ = .established ∧
    art10StatisticsAndNotification.expected ⟨.negated, .established⟩ = .negated ∧
    art10StatisticsAndNotification.expected ⟨.established, .negated⟩ = .negated ∧
    art10StatisticsAndNotification.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art10StatisticsAndNotification.reading.source.provision.article.base,
        art10StatisticsAndNotification.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(10, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.StatisticsAndNotification

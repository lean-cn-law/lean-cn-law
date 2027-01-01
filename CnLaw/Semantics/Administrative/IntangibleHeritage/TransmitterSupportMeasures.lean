import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第三十条：支持代表性传承人的措施

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第三十条：

县级以上人民政府文化主管部门根据需要，采取下列措施，支持非物质文化遗产代表性项目的代表性传承人开展传承、传播活动：

（一）提供必要的传承场所；

（二）提供必要的经费资助其开展授徒、传艺、交流等活动；

（三）支持其参与社会公益性活动；

（四）支持其开展传承、传播活动的其他措施。

本模块核验第30条：县级以上人民政府文化主管部门 ∧ 根据需要支持代表性传承人开展传承传播活动 ∧ 采取第(一)至(四)项措施之一 → 第30条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.TransmitterSupportMeasures

open CnLaw CnLaw.Organization

@[legal_model] structure TransmitterSupportMeasuresFacts where
  /-- 县级以上人民政府文化主管部门。 -/
  countyOrAboveCultureDepartment : FactStatus
  /-- 根据需要支持代表性传承人开展传承、传播活动。 -/
  supportsRepresentativeTransmittersAsNeeded : FactStatus
  /-- 第(一)项：提供必要的传承场所。 -/
  providesNecessaryInheritanceVenue : FactStatus
  /-- 第(二)项：提供必要的经费资助其开展授徒、传艺、交流等活动。 -/
  providesNecessaryFundingForApprenticeshipAndExchange : FactStatus
  /-- 第(三)项：支持其参与社会公益性活动。 -/
  supportsParticipationInPublicWelfareActivities : FactStatus
  /-- 第(四)项：支持其开展传承、传播活动的其他措施。 -/
  supportsOtherMeasuresForInheritanceAndDissemination : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30TransmitterSupportMeasures :
    LegalModel (TransmitterSupportMeasuresFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ 30 "1"
       "县级以上人民政府文化主管部门根据需要，采取下列措施，支持非物质文化遗产代表性项目的代表性传承人开展传承、传播活动：\n（一）提供必要的传承场所；\n（二）提供必要的经费资助其开展授徒、传艺、交流等活动；\n（三）支持其参与社会公益性活动；\n（四）支持其开展传承、传播活动的其他措施。"
     methods := [.literal]
     conclusion := "县级以上人民政府文化主管部门 ∧ 根据需要支持代表性传承人开展传承传播活动 ∧ 采取第(一)至(四)项措施之一的，第30条要求成立；否则不成立。"
     scopeNote := "只核第30条：文化主管部门、根据需要支持及四项措施的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为县级以上人民政府文化主管部门，是否根据需要支持代表性传承人开展传承传播活动，是否采取提供传承场所、经费资助、支持公益性活动或者其他措施之一。"] },
   fun f =>
     (f.countyOrAboveCultureDepartment.and
        f.supportsRepresentativeTransmittersAsNeeded).and
        ((((f.providesNecessaryInheritanceVenue.or
          f.providesNecessaryFundingForApprenticeshipAndExchange).or
          f.supportsParticipationInPublicWelfareActivities).or
          f.supportsOtherMeasuresForInheritanceAndDissemination))⟩

theorem art30_transmitter_support_measures_iff (f : TransmitterSupportMeasuresFacts) :
    art30TransmitterSupportMeasures.expected f = .established ↔
      (f.countyOrAboveCultureDepartment = .established ∧
        f.supportsRepresentativeTransmittersAsNeeded = .established ∧
        (f.providesNecessaryInheritanceVenue = .established ∨
          f.providesNecessaryFundingForApprenticeshipAndExchange = .established ∨
          f.supportsParticipationInPublicWelfareActivities = .established ∨
          f.supportsOtherMeasuresForInheritanceAndDissemination = .established)) := by
  unfold art30TransmitterSupportMeasures
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art30_transmitter_support_measures_negated_iff (f : TransmitterSupportMeasuresFacts) :
    art30TransmitterSupportMeasures.expected f = .negated ↔
      (f.countyOrAboveCultureDepartment = .negated ∨
        f.supportsRepresentativeTransmittersAsNeeded = .negated ∨
        (f.providesNecessaryInheritanceVenue = .negated ∧
          f.providesNecessaryFundingForApprenticeshipAndExchange = .negated ∧
          f.supportsParticipationInPublicWelfareActivities = .negated ∧
          f.supportsOtherMeasuresForInheritanceAndDissemination = .negated)) := by
  unfold art30TransmitterSupportMeasures
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art30_transmitter_support_measures_edges :
    art30TransmitterSupportMeasures.expected ⟨.established, .established, .established, .negated, .negated, .negated⟩ = .established ∧
    art30TransmitterSupportMeasures.expected ⟨.established, .established, .negated, .established, .negated, .negated⟩ = .established ∧
    art30TransmitterSupportMeasures.expected ⟨.established, .established, .negated, .negated, .established, .negated⟩ = .established ∧
    art30TransmitterSupportMeasures.expected ⟨.established, .established, .negated, .negated, .negated, .established⟩ = .established ∧
    art30TransmitterSupportMeasures.expected ⟨.established, .established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art30TransmitterSupportMeasures.expected ⟨.negated, .established, .established, .negated, .negated, .negated⟩ = .negated ∧
    art30TransmitterSupportMeasures.expected ⟨.established, .established, .undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art30TransmitterSupportMeasures.reading.source.provision.article.base,
        art30TransmitterSupportMeasures.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(30, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.TransmitterSupportMeasures

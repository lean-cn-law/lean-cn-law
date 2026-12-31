import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第七十六条：体育产业统计

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第七十六条：

国家完善体育产业统计体系，开展体育产业统计监测，定期发布体育产业数据。

本模块核验第76条：国家完善体育产业统计体系 ∧ 开展体育产业统计监测 ∧ 定期发布体育产业数据 → 第76条要求成立。
统计与发布要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsIndustryStatistics

open CnLaw CnLaw.Organization

@[legal_model] structure SportsIndustryStatisticsFacts where
  /-- 国家完善体育产业统计体系。 -/
  improvesSportsIndustryStatisticalSystem : FactStatus
  /-- 开展体育产业统计监测。 -/
  carriesOutSportsIndustryStatisticalMonitoring : FactStatus
  /-- 定期发布体育产业数据。 -/
  regularlyPublishesSportsIndustryData : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art76SportsIndustryStatistics :
    LegalModel (SportsIndustryStatisticsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 76 "1"
       "国家完善体育产业统计体系，开展体育产业统计监测，定期发布体育产业数据。"
     methods := [.literal]
     conclusion := "完善体育产业统计体系 ∧ 开展体育产业统计监测 ∧ 定期发布体育产业数据的，第76条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第76条三要件：统计体系、统计监测与定期发布的认定由外部事实或有权解释核定。"
     externalFacts := ["是否完善体育产业统计体系，是否开展体育产业统计监测，是否定期发布体育产业数据。"] },
   fun f =>
     (f.improvesSportsIndustryStatisticalSystem.and
        f.carriesOutSportsIndustryStatisticalMonitoring).and
        f.regularlyPublishesSportsIndustryData⟩

theorem art76_sports_industry_statistics_iff (f : SportsIndustryStatisticsFacts) :
    art76SportsIndustryStatistics.expected f = .established ↔
      (f.improvesSportsIndustryStatisticalSystem = .established ∧
        f.carriesOutSportsIndustryStatisticalMonitoring = .established ∧
        f.regularlyPublishesSportsIndustryData = .established) := by
  unfold art76SportsIndustryStatistics
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art76_sports_industry_statistics_negated_iff (f : SportsIndustryStatisticsFacts) :
    art76SportsIndustryStatistics.expected f = .negated ↔
      (f.improvesSportsIndustryStatisticalSystem = .negated ∨
        f.carriesOutSportsIndustryStatisticalMonitoring = .negated ∨
        f.regularlyPublishesSportsIndustryData = .negated) := by
  unfold art76SportsIndustryStatistics
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art76_sports_industry_statistics_edges :
    art76SportsIndustryStatistics.expected ⟨.established, .established, .established⟩ = .established ∧
    art76SportsIndustryStatistics.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art76SportsIndustryStatistics.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art76SportsIndustryStatistics.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art76SportsIndustryStatistics.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art76SportsIndustryStatistics.reading.source.provision.article.base,
        art76SportsIndustryStatistics.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(76, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsIndustryStatistics

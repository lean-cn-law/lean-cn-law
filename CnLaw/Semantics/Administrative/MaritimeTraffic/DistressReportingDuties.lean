import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海上交通安全法》第七十二条：海上险情报告义务

现行《中华人民共和国海上交通安全法》（`cn_04_005`，2021-04-29 修订，2021-09-01 施行）第七十二条：

船舶、海上设施、航空器及人员在海上遇险的，应当立即报告海上搜救中心，不得瞒报、谎报海上险情。

船舶、海上设施、航空器及人员误发遇险报警信号的，除立即向海上搜救中心报告外，还应当采取必要措施消除影响。

其他任何单位、个人发现或者获悉海上险情的，应当立即报告海上搜救中心。

本模块分三款核验第72条：
- 第1款：遇险立即报告海上搜救中心 ∧ 不得瞒报谎报。
- 第2款：误发遇险报警信号 ∧ 立即报告 ∧ 采取必要措施消除影响。
- 第3款：其他单位、个人发现或获悉海上险情 ∧ 立即报告海上搜救中心。
-/

namespace CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 72, "1"⟩
  quotation := "船舶、海上设施、航空器及人员在海上遇险的，应当立即报告海上搜救中心，不得瞒报、谎报海上险情。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 72, "2"⟩
  quotation := "船舶、海上设施、航空器及人员误发遇险报警信号的，除立即向海上搜救中心报告外，还应当采取必要措施消除影响。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", 72, "3"⟩
  quotation := "其他任何单位、个人发现或者获悉海上险情的，应当立即报告海上搜救中心。"

@[legal_model] structure DistressImmediateReportFacts where
  /-- 船舶、海上设施、航空器及人员在海上遇险。 -/
  vesselFacilityAircraftOrPersonInDistress : FactStatus
  /-- 立即报告海上搜救中心。 -/
  immediatelyReportsToMaritimeSearchAndRescueCenter : FactStatus
  /-- 不得瞒报、谎报海上险情。 -/
  noConcealmentOrFalseReport : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72DistressImmediateReport :
    LegalModel (DistressImmediateReportFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "海上遇险 ∧ 立即报告海上搜救中心 ∧ 不瞒报谎报的，第72条第1款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第72条第1款三要件：遇险、立即报告与不得瞒报谎报的认定由外部事实或有权解释核定。"
     externalFacts := ["是否船舶、海上设施、航空器及人员在海上遇险，是否立即报告海上搜救中心，是否无瞒报谎报。"] },
   fun f =>
     (f.vesselFacilityAircraftOrPersonInDistress.and
        f.immediatelyReportsToMaritimeSearchAndRescueCenter).and
        f.noConcealmentOrFalseReport⟩

theorem art72_distress_immediate_report_iff (f : DistressImmediateReportFacts) :
    art72DistressImmediateReport.expected f = .established ↔
      (f.vesselFacilityAircraftOrPersonInDistress = .established ∧
        f.immediatelyReportsToMaritimeSearchAndRescueCenter = .established ∧
        f.noConcealmentOrFalseReport = .established) := by
  unfold art72DistressImmediateReport
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art72_distress_immediate_report_negated_iff (f : DistressImmediateReportFacts) :
    art72DistressImmediateReport.expected f = .negated ↔
      (f.vesselFacilityAircraftOrPersonInDistress = .negated ∨
        f.immediatelyReportsToMaritimeSearchAndRescueCenter = .negated ∨
        f.noConcealmentOrFalseReport = .negated) := by
  unfold art72DistressImmediateReport
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art72_distress_immediate_report_edges :
    art72DistressImmediateReport.expected ⟨.established, .established, .established⟩ = .established ∧
    art72DistressImmediateReport.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art72DistressImmediateReport.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art72DistressImmediateReport.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art72DistressImmediateReport.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure FalseAlarmReportFacts where
  /-- 船舶、海上设施、航空器及人员误发遇险报警信号。 -/
  mistakenlySentDistressAlertSignal : FactStatus
  /-- 立即向海上搜救中心报告。 -/
  immediatelyReportsToMaritimeSearchAndRescueCenter : FactStatus
  /-- 采取必要措施消除影响。 -/
  takesNecessaryMeasuresToEliminateImpact : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72FalseAlarmReport :
    LegalModel (FalseAlarmReportFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "误发遇险报警信号 ∧ 立即向海上搜救中心报告 ∧ 采取必要措施消除影响的，第72条第2款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第72条第2款三要件：误发信号、立即报告与消除措施的认定由外部事实或有权解释核定。"
     externalFacts := ["是否误发遇险报警信号，是否立即向海上搜救中心报告，是否采取必要措施消除影响。"] },
   fun f =>
     (f.mistakenlySentDistressAlertSignal.and
        f.immediatelyReportsToMaritimeSearchAndRescueCenter).and
        f.takesNecessaryMeasuresToEliminateImpact⟩

theorem art72_false_alarm_report_iff (f : FalseAlarmReportFacts) :
    art72FalseAlarmReport.expected f = .established ↔
      (f.mistakenlySentDistressAlertSignal = .established ∧
        f.immediatelyReportsToMaritimeSearchAndRescueCenter = .established ∧
        f.takesNecessaryMeasuresToEliminateImpact = .established) := by
  unfold art72FalseAlarmReport
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art72_false_alarm_report_negated_iff (f : FalseAlarmReportFacts) :
    art72FalseAlarmReport.expected f = .negated ↔
      (f.mistakenlySentDistressAlertSignal = .negated ∨
        f.immediatelyReportsToMaritimeSearchAndRescueCenter = .negated ∨
        f.takesNecessaryMeasuresToEliminateImpact = .negated) := by
  unfold art72FalseAlarmReport
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art72_false_alarm_report_edges :
    art72FalseAlarmReport.expected ⟨.established, .established, .established⟩ = .established ∧
    art72FalseAlarmReport.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art72FalseAlarmReport.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art72FalseAlarmReport.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art72FalseAlarmReport.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure OtherObserverReportFacts where
  /-- 其他任何单位、个人发现或者获悉海上险情。 -/
  otherUnitOrIndividualDiscoversOrLearnsOfDistress : FactStatus
  /-- 立即报告海上搜救中心。 -/
  immediatelyReportsToMaritimeSearchAndRescueCenter : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72OtherObserverReport :
    LegalModel (OtherObserverReportFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "其他单位、个人发现或获悉海上险情 ∧ 立即报告海上搜救中心的，第72条第3款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第72条第3款两要件：其他单位个人知悉险情与立即报告的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有其他单位、个人发现或获悉海上险情，是否立即报告海上搜救中心。"] },
   fun f =>
     f.otherUnitOrIndividualDiscoversOrLearnsOfDistress.and
       f.immediatelyReportsToMaritimeSearchAndRescueCenter⟩

theorem art72_other_observer_report_iff (f : OtherObserverReportFacts) :
    art72OtherObserverReport.expected f = .established ↔
      (f.otherUnitOrIndividualDiscoversOrLearnsOfDistress = .established ∧
        f.immediatelyReportsToMaritimeSearchAndRescueCenter = .established) := by
  unfold art72OtherObserverReport
  simp only [FactStatus.and_eq_established_iff]

theorem art72_other_observer_report_negated_iff (f : OtherObserverReportFacts) :
    art72OtherObserverReport.expected f = .negated ↔
      (f.otherUnitOrIndividualDiscoversOrLearnsOfDistress = .negated ∨
        f.immediatelyReportsToMaritimeSearchAndRescueCenter = .negated) := by
  unfold art72OtherObserverReport
  simp only [FactStatus.and_eq_negated_iff]

theorem art72_other_observer_report_edges :
    art72OtherObserverReport.expected ⟨.established, .established⟩ = .established ∧
    art72OtherObserverReport.expected ⟨.negated, .established⟩ = .negated ∧
    art72OtherObserverReport.expected ⟨.established, .negated⟩ = .negated ∧
    art72OtherObserverReport.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art72DistressImmediateReport.reading.source.provision.article.base,
        art72DistressImmediateReport.reading.source.provision.paragraph),
     (art72FalseAlarmReport.reading.source.provision.article.base,
        art72FalseAlarmReport.reading.source.provision.paragraph),
     (art72OtherObserverReport.reading.source.provision.article.base,
        art72OtherObserverReport.reading.source.provision.paragraph)] =
      [(72, "1"), (72, "2"), (72, "3")] := rfl

end CnLaw.Semantics.Administrative.MaritimeTraffic.DistressReportingDuties

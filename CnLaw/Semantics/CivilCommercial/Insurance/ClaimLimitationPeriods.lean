import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国保险法》第二十六条：保险金请求的诉讼时效期间

现行《中华人民共和国保险法》（`cn_03_010`，2015-04-24 修正并施行）第二十六条：

人寿保险以外的其他保险的被保险人或者受益人，向保险人请求赔偿或者给付保险金的诉讼时效期间为二年，自其知道或者应当知道保险事故发生之日起计算。

人寿保险的被保险人或者受益人向保险人请求给付保险金的诉讼时效期间为五年，自其知道或者应当知道保险事故发生之日起计算。

只核第26条明文的二年、五年期限。按民法典第200至203条的一般算法，使用核定的起算事实、
公历对应日、法定休假日顺延与末日时刻。不处理时效中止、中断、延长或规范适用争议。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 26, "1"⟩
  quotation := "人寿保险以外的其他保险的被保险人或者受益人，向保险人请求赔偿或者给付保险金的诉讼时效期间为二年，自其知道或者应当知道保险事故发生之日起计算。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 26, "2"⟩
  quotation := "人寿保险的被保险人或者受益人向保险人请求给付保险金的诉讼时效期间为五年，自其知道或者应当知道保险事故发生之日起计算。"

@[legal_model] structure ClaimDates where
  /-- 核定的知道或者应当知道保险事故发生之日。 -/
  knowledge : Ymd
  /-- 本次请求日。 -/
  request : Ymd
  /-- 已核实的日历，逐日标明相关法定休假日与调休工作日。 -/
  calendar : RangeSchedule
  /-- 末日的请求分钟及截止分钟。一般截止为 1440，有业务时间时按停止业务时间。 -/
  lastDayClock : Option (Nat × Nat)
  deriving DecidableEq, Repr

@[legal_auxiliary "按公历年计算对应日、月末回落和法定休假日顺延后核对时点"]
def claimTiming (years : Nat) : Option ClaimDates → TimeOutcome DeadlineStatus
  | none => .unknown .unverifiedFact
  | some d =>
    (computePeriodEnd d.knowledge (.years years) .excludeStartDay .rolloverToNextWorkday
      d.calendar.classify).bind fun last =>
        checkDeadline d.knowledge last d.request d.lastDayClock

@[legal_auxiliary "保留公历核验的未知状态"]
def timingStatus : TimeOutcome DeadlineStatus → FactStatus
  | .determined .timely => .established
  | .determined .expired => .negated
  | .unknown _ => .undetermined

theorem art26_timing_iff (n : Nat) (d : ClaimDates) (result : DeadlineStatus) :
    claimTiming n (some d) = .determined result ↔
      ∃ last, computePeriodEnd d.knowledge (.years n) .excludeStartDay .rolloverToNextWorkday
        d.calendar.classify = .determined last ∧
        checkDeadline d.knowledge last d.request d.lastDayClock = .determined result := by
  cases h : computePeriodEnd d.knowledge (.years n) .excludeStartDay .rolloverToNextWorkday
    d.calendar.classify <;> simp [claimTiming, h, TimeOutcome.bind]

theorem art26_timing_unknown_iff (t : TimeOutcome DeadlineStatus) :
    timingStatus t = .undetermined ↔ ∃ reason, t = .unknown reason := by
  cases t with
  | determined x => cases x <;> simp [timingStatus]
  | unknown => simp [timingStatus]

private theorem timely_iff (t : TimeOutcome DeadlineStatus) :
    timingStatus t = .established ↔ t = .determined .timely := by
  cases t with
  | determined x => cases x <;> simp [timingStatus]
  | unknown => simp [timingStatus]

private theorem expired_iff (t : TimeOutcome DeadlineStatus) :
    timingStatus t = .negated ↔ t = .determined .expired := by
  cases t with
  | determined x => cases x <;> simp [timingStatus]
  | unknown => simp [timingStatus]

@[legal_model] structure NonLifeLimitationFacts where
  /-- 属于人寿保险以外的其他保险。 -/
  belongsToNonLifeInsurance : FactStatus
  /-- 被保险人或者受益人向保险人请求赔偿或者给付保险金。 -/
  insuredOrBeneficiaryClaims : FactStatus
  /-- 核定的起算日、请求日、日历和末日时刻。日期未核实时用 none。 -/
  dates : Option ClaimDates
  deriving DecidableEq, Repr

@[legal_model] def art26NonLifeLimitation :
    LegalModel (NonLifeLimitationFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal, .systematic]
     conclusion := "人寿保险以外的其他保险的被保险人或者受益人向保险人请求赔偿或者给付保险金，按本款二年期间核验是否及时。"
     scopeNote := "仅按本款和民法典第200至203条一般期间算法核验。日历须按适用规则核实。日期、日历或末日时刻证据不足时，时间项待核。不含中止、中断、延长及期间规则适用之争。"
     externalFacts := ["险种、主体和请求内容、知道或应当知道保险事故发生之日、请求日、所需日历和末日时刻。"] },
   fun f => f.belongsToNonLifeInsurance.and (f.insuredOrBeneficiaryClaims.and
     (timingStatus (claimTiming 2 f.dates)))⟩

theorem art26_non_life_limitation_iff (f : NonLifeLimitationFacts) :
    art26NonLifeLimitation.expected f = .established ↔
      f.belongsToNonLifeInsurance = .established ∧ f.insuredOrBeneficiaryClaims = .established ∧
      claimTiming 2 f.dates = .determined .timely := by
  simp only [art26NonLifeLimitation, FactStatus.and_eq_established_iff, timely_iff]

theorem art26_non_life_limitation_negated_iff (f : NonLifeLimitationFacts) :
    art26NonLifeLimitation.expected f = .negated ↔
      f.belongsToNonLifeInsurance = .negated ∨ f.insuredOrBeneficiaryClaims = .negated ∨
      claimTiming 2 f.dates = .determined .expired := by
  simp only [art26NonLifeLimitation, FactStatus.and_eq_negated_iff, expired_iff]

/-- 假设日历仅演示对应日与顺延，不代表实际放假安排。 -/
theorem art26_non_life_limitation_edges :
    let marchExample (year day : Nat) (holiday : Bool)
        (clock : Option (Nat × Nat)) : Option ClaimDates :=
      some { knowledge := ⟨year, 3, 11⟩
             request := ⟨2026, 3, day⟩
             calendar := { rangeStart := ⟨2026, 3, 11⟩
                           rangeEnd := ⟨2026, 3, 13⟩
                           statutoryHolidays := if holiday then [⟨2026, 3, 11⟩] else []
                           weekendsAreHolidays := false }
             lastDayClock := clock }
    art26NonLifeLimitation.expected ⟨.established, .established, marchExample 2024 11 false (some (1020, 1020))⟩ = .established ∧
    art26NonLifeLimitation.expected ⟨.established, .established, marchExample 2024 11 false (some (1021, 1020))⟩ = .negated ∧
    art26NonLifeLimitation.expected ⟨.established, .established, marchExample 2024 11 false none⟩ = .undetermined ∧
    art26NonLifeLimitation.expected ⟨.established, .established, marchExample 2024 12 false none⟩ = .negated ∧
    art26NonLifeLimitation.expected ⟨.established, .established, marchExample 2024 13 false none⟩ = .negated ∧
    art26NonLifeLimitation.expected ⟨.established, .established, marchExample 2024 12 true (some (900, 1440))⟩ = .established ∧
    art26NonLifeLimitation.expected ⟨.established, .established, marchExample 2024 13 true none⟩ = .negated ∧
    art26NonLifeLimitation.expected ⟨.established, .established, none⟩ = .undetermined ∧
    art26NonLifeLimitation.expected ⟨.undetermined, .established, marchExample 2024 11 false (some (1020, 1020))⟩ = .undetermined ∧
    art26NonLifeLimitation.expected ⟨.negated, .established, marchExample 2024 11 false (some (1020, 1020))⟩ = .negated ∧
    art26NonLifeLimitation.expected ⟨.established, .negated, marchExample 2024 11 false (some (1020, 1020))⟩ = .negated ∧
    art26NonLifeLimitation.expected ⟨.established, .undetermined, marchExample 2024 11 false (some (1020, 1020))⟩ = .undetermined := by
  decide +kernel

@[legal_model] structure LifeLimitationFacts where
  /-- 属于人寿保险。 -/
  belongsToLifeInsurance : FactStatus
  /-- 被保险人或者受益人向保险人请求给付保险金。 -/
  insuredOrBeneficiaryClaims : FactStatus
  /-- 核定的起算日、请求日、日历和末日时刻。日期未核实时用 none。 -/
  dates : Option ClaimDates
  deriving DecidableEq, Repr

@[legal_model] def art26LifeLimitation :
    LegalModel (LifeLimitationFacts → FactStatus) :=
  ⟨{ source := paragraph2Text
     methods := [.literal, .systematic]
     conclusion := "人寿保险的被保险人或者受益人向保险人请求给付保险金，按本款五年期间核验是否及时。"
     scopeNote := "仅按本款和民法典第200至203条一般期间算法核验。日历须按适用规则核实。日期、日历或末日时刻证据不足时，时间项待核。不含中止、中断、延长及期间规则适用之争。"
     externalFacts := ["险种、主体和请求内容、知道或应当知道保险事故发生之日、请求日、所需日历和末日时刻。"] },
   fun f => f.belongsToLifeInsurance.and (f.insuredOrBeneficiaryClaims.and
     (timingStatus (claimTiming 5 f.dates)))⟩

theorem art26_life_limitation_iff (f : LifeLimitationFacts) :
    art26LifeLimitation.expected f = .established ↔
      f.belongsToLifeInsurance = .established ∧ f.insuredOrBeneficiaryClaims = .established ∧
      claimTiming 5 f.dates = .determined .timely := by
  simp only [art26LifeLimitation, FactStatus.and_eq_established_iff, timely_iff]

theorem art26_life_limitation_negated_iff (f : LifeLimitationFacts) :
    art26LifeLimitation.expected f = .negated ↔
      f.belongsToLifeInsurance = .negated ∨ f.insuredOrBeneficiaryClaims = .negated ∨
      claimTiming 5 f.dates = .determined .expired := by
  simp only [art26LifeLimitation, FactStatus.and_eq_negated_iff, expired_iff]

/-- 假设日历仅演示对应日与顺延，不代表实际放假安排。 -/
theorem art26_life_limitation_edges :
    let marchExample (year day : Nat) (holiday : Bool)
        (clock : Option (Nat × Nat)) : Option ClaimDates :=
      some { knowledge := ⟨year, 3, 11⟩
             request := ⟨2026, 3, day⟩
             calendar := { rangeStart := ⟨2026, 3, 11⟩
                           rangeEnd := ⟨2026, 3, 13⟩
                           statutoryHolidays := if holiday then [⟨2026, 3, 11⟩] else []
                           weekendsAreHolidays := false }
             lastDayClock := clock }
    art26LifeLimitation.expected ⟨.established, .established, marchExample 2021 11 false (some (1020, 1020))⟩ = .established ∧
    art26LifeLimitation.expected ⟨.established, .established, marchExample 2021 11 false (some (1021, 1020))⟩ = .negated ∧
    art26LifeLimitation.expected ⟨.established, .established, marchExample 2021 11 false none⟩ = .undetermined ∧
    art26LifeLimitation.expected ⟨.established, .established, marchExample 2021 12 false none⟩ = .negated ∧
    art26LifeLimitation.expected ⟨.established, .established, marchExample 2021 13 false none⟩ = .negated ∧
    art26LifeLimitation.expected ⟨.established, .established, marchExample 2021 12 true (some (900, 1440))⟩ = .established ∧
    art26LifeLimitation.expected ⟨.established, .established, marchExample 2021 13 true none⟩ = .negated ∧
    art26LifeLimitation.expected ⟨.established, .established, none⟩ = .undetermined ∧
    art26LifeLimitation.expected ⟨.undetermined, .established, marchExample 2021 11 false (some (1020, 1020))⟩ = .undetermined ∧
    art26LifeLimitation.expected ⟨.negated, .established, marchExample 2021 11 false (some (1020, 1020))⟩ = .negated ∧
    art26LifeLimitation.expected ⟨.established, .negated, marchExample 2021 11 false (some (1020, 1020))⟩ = .negated ∧
    art26LifeLimitation.expected ⟨.established, .undetermined, marchExample 2021 11 false (some (1020, 1020))⟩ = .undetermined := by
  decide +kernel

example :
    [art26NonLifeLimitation.reading.source,
     art26LifeLimitation.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(26, "1"), (26, "2")] := rfl

end CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods

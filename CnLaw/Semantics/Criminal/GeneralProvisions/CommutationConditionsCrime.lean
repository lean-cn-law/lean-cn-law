import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第七十八条：减刑的条件与限度

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第七十八条：

被判处管制、拘役、有期徒刑、无期徒刑的犯罪分子，在执行期间，如果认真遵守监规，接受教育改造，确有悔改表现的，或者有立功表现的，可以减刑；有下列重大立功表现之一的，应当减刑：

（一）阻止他人重大犯罪活动的；

（二）检举监狱内外重大犯罪活动，经查证属实的；

（三）有发明创造或者重大技术革新的；

（四）在日常生产、生活中舍己救人的；

（五）在抗御自然灾害或者排除重大事故中，有突出表现的；

（六）对国家和社会有其他重大贡献的。

减刑以后实际执行的刑期不能少于下列期限：

（一）判处管制、拘役、有期徒刑的，不能少于原判刑期的二分之一；

（二）判处无期徒刑的，不能少于十三年；

（三）人民法院依照本法第五十条第二款规定限制减刑的死刑缓期执行的犯罪分子，缓期执行期满后依法减为无期徒刑的，不能少于二十五年，缓期执行期满后依法减为二十五年有期徒刑的，不能少于二十年。

本模块按「可以减刑 → 应当减刑（重大立功六项）→ 实际执行刑期下限」核验第78条：
可以减刑要件：被判处管制、拘役、有期徒刑、无期徒刑 ∧ 在执行期间 ∧ 认真遵守监规，接受教育改造 ∧ （确有悔改表现或者有立功表现）；
应当减刑要件：被判处管制、拘役、有期徒刑、无期徒刑 ∧ 在执行期间 ∧ 有重大立功表现之一（六项择一）；
实际执行刑期下限按第78条第二款三项核定：有期徒刑以下不能少于原判刑期二分之一（2 × 实际执行 ≥ 原判刑期）；无期徒刑不能少于十三年（13 × 12 个月）；
限制减刑的死缓犯罪分子减为无期徒刑的不能少于二十五年（25 × 12 个月），减为二十五年有期徒刑的不能少于二十年（20 × 12 个月）。

本模块不认定立法缺陷。“认真遵守监规，接受教育改造”“确有悔改表现”“立功表现”“重大立功表现”“限制减刑”“死亡缓期执行”等认定与死刑缓期执行的适用条件（第50条），
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCommutationConditions

open CnLaw CnLaw.Organization

/-! ## 一、第78条第一款：可以减刑的要件 -/

@[legal_model] structure MayCommuteFacts where
  /-- 被判处管制、拘役、有期徒刑、无期徒刑。 -/
  isSentencedToListedPunishments : FactStatus
  /-- 在执行期间。 -/
  duringExecution : FactStatus
  /-- 认真遵守监规，接受教育改造。 -/
  observesRulesAndAcceptsEducation : FactStatus
  /-- 确有悔改表现的，或者有立功表现。 -/
  reformsOrHasMerit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art78MayCommute :
    LegalModel (MayCommuteFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "1"
       "被判处管制、拘役、有期徒刑、无期徒刑的犯罪分子，在执行期间，如果认真遵守监规，接受教育改造，确有悔改表现的，或者有立功表现的，可以减刑"
     methods := [.literal]
     conclusion := "被判处管制、拘役、有期徒刑、无期徒刑 ∧ 在执行期间 ∧ 认真遵守监规，接受教育改造 ∧ （确有悔改表现或者有立功表现）的，第78条第一款可以减刑；四要件之一不成立的不适用。"
     scopeNote := "只核第78条第一款可以减刑的要件：“认真遵守监规，接受教育改造”“确有悔改表现”“立功表现”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否被判处管制、拘役、有期徒刑、无期徒刑，是否在执行期间，是否认真遵守监规，接受教育改造，是否确有悔改表现或者有立功表现。"] },
   fun f =>
     ((f.isSentencedToListedPunishments.and f.duringExecution).and
        f.observesRulesAndAcceptsEducation).and
       f.reformsOrHasMerit⟩

theorem art78_may_commute_iff (f : MayCommuteFacts) :
    art78MayCommute.expected f = .established ↔
      (f.isSentencedToListedPunishments = .established ∧
        f.duringExecution = .established ∧
        f.observesRulesAndAcceptsEducation = .established ∧
        f.reformsOrHasMerit = .established) := by
  unfold art78MayCommute
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art78_may_commute_negated_iff (f : MayCommuteFacts) :
    art78MayCommute.expected f = .negated ↔
      (f.isSentencedToListedPunishments = .negated ∨
        f.duringExecution = .negated ∨
        f.observesRulesAndAcceptsEducation = .negated ∨
        f.reformsOrHasMerit = .negated) := by
  unfold art78MayCommute
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art78_may_commute_edges :
    art78MayCommute.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art78MayCommute.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art78MayCommute.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art78MayCommute.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art78MayCommute.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art78MayCommute.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art78MayCommute.expected ⟨.established, .undetermined, .established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第78条第一款：应当减刑的要件 -/

@[legal_model] structure ShallCommuteFacts where
  /-- 被判处管制、拘役、有期徒刑、无期徒刑。 -/
  isSentencedToListedPunishments : FactStatus
  /-- 在执行期间。 -/
  duringExecution : FactStatus
  /-- 有重大立功表现之一。 -/
  hasMajorMerit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art78ShallCommute :
    LegalModel (ShallCommuteFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "1"
       "有下列重大立功表现之一的，应当减刑"
     methods := [.literal]
     conclusion := "被判处管制、拘役、有期徒刑、无期徒刑 ∧ 在执行期间 ∧ 有重大立功表现之一的，第78条第一款应当减刑；三要件之一不成立的不适用。"
     scopeNote := "只核第78条第一款应当减刑的要件（重大立功六项见本模块另一模型）；“重大立功表现”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否被判处管制、拘役、有期徒刑、无期徒刑，是否在执行期间，是否有重大立功表现之一。"] },
   fun f =>
     (f.isSentencedToListedPunishments.and f.duringExecution).and
       f.hasMajorMerit⟩

theorem art78_shall_commute_iff (f : ShallCommuteFacts) :
    art78ShallCommute.expected f = .established ↔
      (f.isSentencedToListedPunishments = .established ∧
        f.duringExecution = .established ∧
        f.hasMajorMerit = .established) := by
  unfold art78ShallCommute
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art78_shall_commute_negated_iff (f : ShallCommuteFacts) :
    art78ShallCommute.expected f = .negated ↔
      (f.isSentencedToListedPunishments = .negated ∨
        f.duringExecution = .negated ∨
        f.hasMajorMerit = .negated) := by
  unfold art78ShallCommute
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art78_shall_commute_edges :
    art78ShallCommute.expected ⟨.established, .established, .established⟩ = .established ∧
    art78ShallCommute.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art78ShallCommute.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art78ShallCommute.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art78ShallCommute.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art78ShallCommute.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第78条第一款：重大立功表现的六项 -/

@[legal_model] structure MajorMeritFacts where
  /-- （一）阻止他人重大犯罪活动。 -/
  stopsOthersMajorCrime : FactStatus
  /-- （二）检举监狱内外重大犯罪活动，经查证属实。 -/
  reportsMajorCrimeVerified : FactStatus
  /-- （三）有发明创造或者重大技术革新。 -/
  inventionOrMajorTechnicalInnovation : FactStatus
  /-- （四）在日常生产、生活中舍己救人。 -/
  sacrificesSelfToSaveOthers : FactStatus
  /-- （五）在抗御自然灾害或者排除重大事故中，有突出表现。 -/
  outstandingInDisasterRelief : FactStatus
  /-- （六）对国家和社会有其他重大贡献。 -/
  otherMajorContribution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art78MajorMeritDefinition :
    LegalModel (MajorMeritFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "1"
       "有下列重大立功表现之一的，应当减刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "1"
         "阻止他人重大犯罪活动的", .relatedProvision, "第78条第一款第（一）项。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "1"
         "检举监狱内外重大犯罪活动，经查证属实的", .relatedProvision, "第78条第一款第（二）项。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "1"
         "有发明创造或者重大技术革新的", .relatedProvision, "第78条第一款第（三）项。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "1"
         "在日常生产、生活中舍己救人的", .relatedProvision, "第78条第一款第（四）项。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "1"
         "在抗御自然灾害或者排除重大事故中，有突出表现的", .relatedProvision, "第78条第一款第（五）项。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "1"
         "对国家和社会有其他重大贡献的", .relatedProvision, "第78条第一款第（六）项。"⟩]
     methods := [.literal, .systematic]
     conclusion := "具有第78条第一款第（一）至（六）项重大立功表现之一（择一）的，属于有重大立功表现之一；六项均不成立的，不属于。"
     scopeNote := "只核第78条第一款重大立功六项的择一刻画；各项事实的认定由外部事实或有权解释核定。"
     externalFacts := ["是否具有第（一）至（六）项重大立功表现之一（逐项）。"] },
   fun f =>
     ((((f.stopsOthersMajorCrime.or f.reportsMajorCrimeVerified).or
        f.inventionOrMajorTechnicalInnovation).or
       f.sacrificesSelfToSaveOthers).or f.outstandingInDisasterRelief).or
       f.otherMajorContribution⟩

theorem art78_major_merit_definition_iff (f : MajorMeritFacts) :
    art78MajorMeritDefinition.expected f = .established ↔
      (f.stopsOthersMajorCrime = .established ∨
        f.reportsMajorCrimeVerified = .established ∨
        f.inventionOrMajorTechnicalInnovation = .established ∨
        f.sacrificesSelfToSaveOthers = .established ∨
        f.outstandingInDisasterRelief = .established ∨
        f.otherMajorContribution = .established) := by
  unfold art78MajorMeritDefinition
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art78_major_merit_definition_negated_iff (f : MajorMeritFacts) :
    art78MajorMeritDefinition.expected f = .negated ↔
      (f.stopsOthersMajorCrime = .negated ∧
        f.reportsMajorCrimeVerified = .negated ∧
        f.inventionOrMajorTechnicalInnovation = .negated ∧
        f.sacrificesSelfToSaveOthers = .negated ∧
        f.outstandingInDisasterRelief = .negated ∧
        f.otherMajorContribution = .negated) := by
  unfold art78MajorMeritDefinition
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art78_major_merit_definition_edges :
    art78MajorMeritDefinition.expected ⟨.established, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art78MajorMeritDefinition.expected ⟨.negated, .established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art78MajorMeritDefinition.expected ⟨.negated, .negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art78MajorMeritDefinition.expected ⟨.negated, .negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art78MajorMeritDefinition.expected ⟨.negated, .negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art78MajorMeritDefinition.expected ⟨.negated, .negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art78MajorMeritDefinition.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art78MajorMeritDefinition.expected ⟨.undetermined, .negated, .negated, .negated, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 四、第78条第二款第（一）项：不能少于原判刑期的二分之一 -/

@[legal_model] structure HalfTermFloorFacts where
  /-- 原判刑期月数。 -/
  originalTermMonths : Nat
  /-- 减刑后实际执行月数。 -/
  actualServedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art78HalfTermFloor :
    LegalModel (HalfTermFloorFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "2"
       "（一）判处管制、拘役、有期徒刑的，不能少于原判刑期的二分之一"
     methods := [.literal, .systematic]
     conclusion := "判处管制、拘役、有期徒刑的，减刑以后实际执行刑期须满足 2 × 实际执行 ≥ 原判刑期（不能少于原判刑期的二分之一）。"
     scopeNote := "只核第78条第二款第（一）项“不能少于原判刑期的二分之一”的比例下限（以月为单位，避免除法舍入）。"
     assumptions := ["刑期以整月表示。", "二分之一以 2 × 实际执行 ≥ 原判刑期 的整数不等式刻画。"]
     externalFacts := ["原判刑期月数，减刑后实际执行月数。"] },
   fun f => FactStatus.ofBool (decide (f.originalTermMonths ≤ 2 * f.actualServedMonths))⟩

theorem art78_half_term_floor_iff (f : HalfTermFloorFacts) :
    art78HalfTermFloor.expected f = .established ↔
      f.originalTermMonths ≤ 2 * f.actualServedMonths := by
  unfold art78HalfTermFloor
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art78_half_term_floor_negated_iff (f : HalfTermFloorFacts) :
    art78HalfTermFloor.expected f = .negated ↔
      2 * f.actualServedMonths < f.originalTermMonths := by
  unfold art78HalfTermFloor
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art78_half_term_floor_edges :
    art78HalfTermFloor.expected ⟨120, 59⟩ = .negated ∧
    art78HalfTermFloor.expected ⟨120, 60⟩ = .established ∧
    art78HalfTermFloor.expected ⟨120, 61⟩ = .established ∧
    art78HalfTermFloor.expected ⟨121, 60⟩ = .negated := by
  decide

/-! ## 五、第78条第二款第（二）项：无期徒刑不能少于十三年 -/

@[legal_model] structure LifeTermFloorFacts where
  /-- 减刑后实际执行月数。 -/
  actualServedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art78LifeImprisonmentFloor :
    LegalModel (LifeTermFloorFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "2"
       "（二）判处无期徒刑的，不能少于十三年"
     methods := [.literal, .systematic]
     conclusion := "判处无期徒刑的，减刑以后实际执行刑期不能少于十三年（13 × 12 个月）。"
     scopeNote := "只核第78条第二款第（二）项无期徒刑减刑后实际执行十三年下限。"
     assumptions := ["一年按12个月折算。"]
     externalFacts := ["减刑后实际执行月数。"] },
   fun f => FactStatus.ofBool (decide (13 * 12 ≤ f.actualServedMonths))⟩

theorem art78_life_imprisonment_floor_iff (f : LifeTermFloorFacts) :
    art78LifeImprisonmentFloor.expected f = .established ↔
      13 * 12 ≤ f.actualServedMonths := by
  unfold art78LifeImprisonmentFloor
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art78_life_imprisonment_floor_negated_iff (f : LifeTermFloorFacts) :
    art78LifeImprisonmentFloor.expected f = .negated ↔
      f.actualServedMonths < 13 * 12 := by
  unfold art78LifeImprisonmentFloor
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art78_life_imprisonment_floor_edges :
    art78LifeImprisonmentFloor.expected ⟨155⟩ = .negated ∧
    art78LifeImprisonmentFloor.expected ⟨156⟩ = .established ∧
    art78LifeImprisonmentFloor.expected ⟨157⟩ = .established := by
  decide

/-! ## 六、第78条第二款第（三）项：限制减刑死缓犯人的下限（25 年/20 年） -/

@[legal_model] def art78RestrictedLifeReductionFloor :
    LegalModel (LifeTermFloorFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "2"
       "缓期执行期满后依法减为无期徒刑的，不能少于二十五年"
     methods := [.literal, .systematic]
     conclusion := "人民法院依照第50条第二款规定限制减刑的死刑缓期执行的犯罪分子，缓期执行期满后依法减为无期徒刑的，减刑后实际执行刑期不能少于二十五年（25 × 12 个月）。"
     scopeNote := "只核第78条第二款第（三）项减为无期徒刑的二十五年下限；限制减刑的适用条件（第50条第二款）由外部核定。"
     assumptions := ["一年按12个月折算。"]
     externalFacts := ["减刑后实际执行月数。"] },
   fun f => FactStatus.ofBool (decide (25 * 12 ≤ f.actualServedMonths))⟩

theorem art78_restricted_life_reduction_floor_iff (f : LifeTermFloorFacts) :
    art78RestrictedLifeReductionFloor.expected f = .established ↔
      25 * 12 ≤ f.actualServedMonths := by
  unfold art78RestrictedLifeReductionFloor
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art78_restricted_life_reduction_floor_negated_iff (f : LifeTermFloorFacts) :
    art78RestrictedLifeReductionFloor.expected f = .negated ↔
      f.actualServedMonths < 25 * 12 := by
  unfold art78RestrictedLifeReductionFloor
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art78_restricted_life_reduction_floor_edges :
    art78RestrictedLifeReductionFloor.expected ⟨299⟩ = .negated ∧
    art78RestrictedLifeReductionFloor.expected ⟨300⟩ = .established ∧
    art78RestrictedLifeReductionFloor.expected ⟨301⟩ = .established := by
  decide

@[legal_model] def art78RestrictedTwentyFiveYearReductionFloor :
    LegalModel (LifeTermFloorFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 78 "2"
       "缓期执行期满后依法减为二十五年有期徒刑的，不能少于二十年"
     methods := [.literal, .systematic]
     conclusion := "人民法院依照第50条第二款规定限制减刑的死刑缓期执行的犯罪分子，缓期执行期满后依法减为二十五年有期徒刑的，减刑后实际执行刑期不能少于二十年（20 × 12 个月）。"
     scopeNote := "只核第78条第二款第（三）项减为二十五年有期徒刑的二十年下限；限制减刑的适用条件（第50条第二款）由外部核定。"
     assumptions := ["一年按12个月折算。"]
     externalFacts := ["减刑后实际执行月数。"] },
   fun f => FactStatus.ofBool (decide (20 * 12 ≤ f.actualServedMonths))⟩

theorem art78_restricted_twenty_five_year_reduction_floor_iff (f : LifeTermFloorFacts) :
    art78RestrictedTwentyFiveYearReductionFloor.expected f = .established ↔
      20 * 12 ≤ f.actualServedMonths := by
  unfold art78RestrictedTwentyFiveYearReductionFloor
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art78_restricted_twenty_five_year_reduction_floor_negated_iff
    (f : LifeTermFloorFacts) :
    art78RestrictedTwentyFiveYearReductionFloor.expected f = .negated ↔
      f.actualServedMonths < 20 * 12 := by
  unfold art78RestrictedTwentyFiveYearReductionFloor
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art78_restricted_twenty_five_year_reduction_floor_edges :
    art78RestrictedTwentyFiveYearReductionFloor.expected ⟨239⟩ = .negated ∧
    art78RestrictedTwentyFiveYearReductionFloor.expected ⟨240⟩ = .established ∧
    art78RestrictedTwentyFiveYearReductionFloor.expected ⟨241⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art78MayCommute.reading.source.provision.article.base,
        art78MayCommute.reading.source.provision.paragraph),
      (art78ShallCommute.reading.source.provision.article.base,
        art78ShallCommute.reading.source.provision.paragraph),
      (art78MajorMeritDefinition.reading.source.provision.article.base,
        art78MajorMeritDefinition.reading.source.provision.paragraph),
      (art78HalfTermFloor.reading.source.provision.article.base,
        art78HalfTermFloor.reading.source.provision.paragraph),
      (art78LifeImprisonmentFloor.reading.source.provision.article.base,
        art78LifeImprisonmentFloor.reading.source.provision.paragraph),
      (art78RestrictedLifeReductionFloor.reading.source.provision.article.base,
        art78RestrictedLifeReductionFloor.reading.source.provision.paragraph),
      (art78RestrictedTwentyFiveYearReductionFloor.reading.source.provision.article.base,
        art78RestrictedTwentyFiveYearReductionFloor.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(78, "1"), (78, "1"), (78, "1"), (78, "2"), (78, "2"), (78, "2"), (78, "2")] := rfl

-- 核对辅助法源条号（同条第一款），防止辅助法源条文错位。
example : art78MajorMeritDefinition.supporting.map
    (fun s => s.provision.article.base) = [78, 78, 78, 78, 78, 78] := rfl

end CnLaw.Semantics.CriminalCommutationConditions

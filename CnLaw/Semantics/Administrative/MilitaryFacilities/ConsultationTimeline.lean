import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《军事设施保护法》第 36 条第 2 款：再次征求意见的轮次没有总期限

《中华人民共和国军事设施保护法》（2021-08-01 施行，全国骨架 `cn_04_016`）第 36 条：

- 第 1 款：编制规划、安排可能影响军事设施保护的建设项目，应当书面征求有关军事机关意见。
- 第 2 款：审批部门应当审查征求意见情况；未征求意见的应当要求补充；
  **建设项目内容在审批过程中发生的改变可能影响军事设施保护的，应当再次征求**。
- 第 3 款：军事机关应当自收到征求意见函之日起三十日内书面答复；需要请示上级机关或者勘察、测量、测试的，
  答复时间可以适当延长，但通常不得超过九十日。

第 36 条的单轮答复期限（30 日基准、90 日「通常」上限及超 90 日的外部例外认定）与审批门控
已由 #2019 的 `ProtectionAndApprovals.lean` 建模，本模块不重复，只核对它没有覆盖的一点：

**第 2 款只规定「内容改变可能影响保护时应当再次征求」，既没有限制再次征求的次数，
也没有为整个审批设定总期限。** 因此多轮答复的合计时间随内容改变次数增长，条文自身不提供总上限。

边界：不判断个案中内容改变是否「可能影响军事设施保护」，不判断「通常」如何认定，
也不评价反复变更是否为立法有意保留的制度弹性。日期以同一时基的整数日序号表示。
-/

namespace CnLaw.Semantics.MilitaryFacilities.ConsultationTimeline

open CnLaw CnLaw.Interpretation

/-! ## 一、单轮答复的下限：三十日 -/

/-- 第 36 条第 3 款：军事机关自收到征求意见函之日起三十日内书面答复，故单轮答复不少于三十日。
90 日「通常」上限与超 90 日的外部例外由 `ProtectionAndApprovals.lean` 处理，此处只取三十日下限。 -/
@[legal_model] def minRoundDays : Nat :=
  30

@[legal_model] def minRoundModel : LegalModel Nat :=
  ⟨{ source := ⟨⟨.registered "cn_04_016", "2021-08-01", ArticleId.ordinary 36, "3"⟩,
       "有关军事机关应当自收到征求意见函之日起三十日内提出书面答复意见；需要请示上级军事机关或者需要勘察、测量、测试的，答复时间可以适当延长，但通常不得超过九十日。"⟩
     methods := [.literal]
     conclusion := "每一轮征求意见的答复期限不少于三十日。"
     scopeNote := "只取三十日下限，不涵盖延长与九十日「通常」上限，后者见 ProtectionAndApprovals.lean。"
     externalFacts := [] },
   minRoundDays⟩

/-! ## 二、再次征求由内容改变触发，次数无上限 -/

/-- 第 2 款的触发结构：初始应征求而未征求时须补充一轮；审批中每次「可能影响军事设施保护」的
内容改变各再触发一轮。两项均为条文用语，`supplemented` 对应「要求补充征求意见」。 -/
@[legal_model] structure ReconsultTrace where
  initialConsulted : Bool
  supplemented : Bool
  changes : Nat
  deriving Repr, DecidableEq

/-- 轮次 = （已初始征求则一轮，否则在补充时一轮）+ 每次内容改变一轮。第 2 款未限制 `changes`。 -/
@[legal_model] def rounds (t : ReconsultTrace) : Nat :=
  (if t.initialConsulted then 1 else if t.supplemented then 1 else 0) + t.changes

@[legal_model] def roundsModel : LegalModel (ReconsultTrace → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_04_016", "2021-08-01", ArticleId.ordinary 36, "2"⟩,
       "国务院有关部门或者县级以上地方人民政府有关部门审批前款规定的建设项目，应当审查征求军事机关意见的情况；对未按规定征求军事机关意见的，应当要求补充征求意见；建设项目内容在审批过程中发生的改变可能影响军事设施保护的，应当再次征求有关军事机关的意见。"⟩
     methods := [.literal]
     conclusion := "初始征求一轮，审批中每次可能影响保护的内容改变再触发一轮；条文未限制改变次数。"
     scopeNote := "只核对轮次的触发来源，不判断某次改变是否可能影响军事设施保护，也不判断补充征求是否已实际进行。"
     externalFacts := ["是否已初始征求、未征求时是否补充、审批中内容改变的次数。"] },
   rounds⟩

/-! ## 三、多轮合计时间无总期限 -/

/-- 多轮合计答复时间：每轮不少于三十日，合计不少于 `30 × 轮次`。 -/
@[legal_model] def totalDays (t : ReconsultTrace) (perRoundDays : Nat) : Nat :=
  rounds t * perRoundDays

@[legal_model] def totalDaysModel : LegalModel (ReconsultTrace → Nat → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_04_016", "2021-08-01", ArticleId.ordinary 36, "2"⟩,
       "国务院有关部门或者县级以上地方人民政府有关部门审批前款规定的建设项目，应当审查征求军事机关意见的情况；对未按规定征求军事机关意见的，应当要求补充征求意见；建设项目内容在审批过程中发生的改变可能影响军事设施保护的，应当再次征求有关军事机关的意见。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_04_016", "2021-08-01", ArticleId.ordinary 36, "3"⟩,
       "有关军事机关应当自收到征求意见函之日起三十日内提出书面答复意见；需要请示上级军事机关或者需要勘察、测量、测试的，答复时间可以适当延长，但通常不得超过九十日。"⟩,
       .relatedProvision, "每轮答复不少于三十日，故多轮合计不少于三十日乘以轮次。"⟩]
     conclusion := "多轮再次征求的合计答复时间不少于三十日乘以轮次；条文未为合计设定总期限。"
     scopeNote := "只核对合计时间的下界与无总上限，不涵盖单轮的九十日上限与例外认定。"
     externalFacts := ["审批中内容改变的次数、每轮实际答复天数。"] },
   totalDays⟩

/-- 每轮不少于三十日时，合计时间不少于三十日乘以轮次。防误报；不作为缺陷入库；待法学复核。 -/
theorem total_ge_thirty_per_round (t : ReconsultTrace) (perRoundDays : Nat)
    (h : minRoundDays ≤ perRoundDays) :
    rounds t * minRoundDays ≤ totalDays t perRoundDays := by
  unfold totalDays minRoundDays at *
  exact Nat.mul_le_mul_left _ h

/-- 对任意给定的合计上限，都存在超过它的轮次：条文没有总期限，合计时间不封顶。
防误报；不作为缺陷入库；待法学复核。 -/
theorem no_total_cap (cap : Nat) :
    ∃ t : ReconsultTrace, totalDays t minRoundDays > cap := by
  refine ⟨⟨true, false, cap + 1⟩, ?_⟩
  unfold totalDays rounds minRoundDays
  simp
  omega

/-- 边界：三轮各三十日合计九十日，恰达单轮「通常」上限；四轮即超过，
说明多轮合计可以超过任何单轮口径。防误报；不作为缺陷入库；待法学复核。 -/
theorem three_rounds_reach_single_cap :
    totalDays ⟨true, false, 2⟩ 30 = 90 ∧ totalDays ⟨true, false, 3⟩ 30 > 90 := by
  decide

/-- 补充征求与初始征求在轮次上等价：未征求但已补充时，轮次等于已初始征求时。
防误报；不作为缺陷入库；待法学复核。 -/
theorem supplement_equals_initial (changes : Nat) :
    rounds ⟨false, true, changes⟩ = rounds ⟨true, false, changes⟩ := by
  unfold rounds
  simp

/-- 既未征求也未补充时，轮次只由内容改变次数决定；此时补充义务尚未履行，
条文对该状态的轮次不作规定，模型不擅自补足。
防误报；不作为缺陷入库；待法学复核。 -/
theorem no_consult_no_supplement_rounds (changes : Nat) :
    rounds ⟨false, false, changes⟩ = changes := by
  unfold rounds
  simp

/-- 轮次随内容改变次数严格递增：每次可能影响保护的改变都确实增加一轮。
防误报；不作为缺陷入库；待法学复核。 -/
theorem rounds_strict_mono (init supp : Bool) (k : Nat) :
    rounds ⟨init, supp, k⟩ < rounds ⟨init, supp, k + 1⟩ := by
  unfold rounds
  cases init <;> cases supp <;> simp <;> omega

/-- 每轮天数固定且为正时，轮次增加使合计时间严格增加。
防误报；不作为缺陷入库；待法学复核。 -/
theorem totalDays_strict_mono (supp : Bool) (k per : Nat) (h : 0 < per) :
    totalDays ⟨true, supp, k⟩ per < totalDays ⟨true, supp, k + 1⟩ per := by
  unfold totalDays
  have hr : rounds ⟨true, supp, k⟩ < rounds ⟨true, supp, k + 1⟩ := rounds_strict_mono _ _ _
  exact Nat.mul_lt_mul_of_pos_right hr h

end CnLaw.Semantics.MilitaryFacilities.ConsultationTimeline

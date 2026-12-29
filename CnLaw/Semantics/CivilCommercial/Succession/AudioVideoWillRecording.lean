import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Succession.ScribedWillWitnesses

/-!
# 《民法典》第 1137 条：录音录像遗嘱的在场身份与录音录像记录

本模块把《中华人民共和国民法典》第一千一百三十七条展开为可核验模型：
以录音录像形式立的遗嘱，应当有两个以上见证人在场见证；
遗嘱人和见证人应当在录音录像中记录其姓名或者肖像，以及年、月、日。

与旧 `WillForm.audioVideo` 布尔模型不同，本模块区分在场见证人名单与录音录像中实际
出现的人员记录，逐人核验“姓名或者肖像”的替代关系，处理重复记录、未在场者被记录、
事实未定与身份冲突，并证明与旧接口的投影关系。录音录像真实性、在场者身份归属、
见证资格及年月日真实性均由外部核定；本模块不判定遗嘱最终效力。
-/

namespace CnLaw.Semantics.AudioVideoWillRecording

open CnLaw
open CnLaw.Organization
open CnLaw.LegalModel
open CnLaw.Semantics.WillFormalityRequirements
open CnLaw.Semantics.PrintedWillWitnesses (Witness)


/-- 录音录像中关于一名人员的记录条目。

`personId` 为被记录人员的身份编号；`nameRecorded`、`likenessRecorded` 为姓名、肖像
是否在录音录像中记录的 `FactStatus` 三态事实；同一个人可以有多条记录条目。 -/
@[legal_model] structure RecordingEntry where
  personId : Nat
  nameRecorded : FactStatus
  likenessRecorded : FactStatus
  deriving Repr, DecidableEq

/-- 一份录音录像遗嘱的事实记录。

`testator` 为遗嘱人身份编号；`present` 为在场见证候选人名单（身份、资格及利害关系
由外部核定，复用 `Witness`）；`recording` 为录音录像中记录的人员名单（可重复）；
`date` 为录音录像中记录年、月、日的完整记录。 -/
@[legal_model] structure Document where
  testator : Nat
  present : List Witness
  recording : List RecordingEntry
  date : WillDate
  deriving Repr, DecidableEq

/-- 录音录像中同一人员的姓名或者肖像记录状态：逐条合并为强 Kleene 析取；
没有任何记录条目的，视为未记录（`negated`）。重复记录只并入同一身份，不增加人数。 -/
@[legal_auxiliary "按身份编号合并录音录像记录条目，纯列表操作"]
def recordedStatusOf (entries : List RecordingEntry) (id : Nat) : FactStatus :=
  entries.foldl
    (fun acc e =>
      if e.personId = id then
        acc.or (e.nameRecorded.or e.likenessRecorded)
      else acc)
    .negated

@[legal_model] def recordedStatus (d : Document) (id : Nat) : FactStatus :=
  recordedStatusOf d.recording id

/-- 在场见证人的身份编号名单。 -/
@[legal_auxiliary "在场见证名单的身份编号投影，不另设法律标准"]
def presentIds (d : Document) : List Nat :=
  d.present.map Witness.id

/-- 在场名单中符合第 1140 条及继承编解释（一）第 24 条的在场合格见证人身份编号。 -/
@[legal_auxiliary "复用既有 Witness.assessed 与 isQualifiedWitness，不另设资格标准"]
def qualifiedIds (d : Document) : List Nat :=
  (d.present.filter fun w => isQualifiedWitness (Witness.assessed w)).map Witness.id

/-- 在场名单及身份核验：在场见证人身份不得重复，遗嘱人不得混入见证人名单。 -/
@[legal_auxiliary "在场见证名单的身份去重与遗嘱人排除检查"]
def rosterConsistent (d : Document) : Bool :=
  decide ((presentIds d).Nodup ∧ d.testator ∉ presentIds d)

/-- 第 1137 条要求核验的人员身份：遗嘱人，以及全部在场合格见证人。 -/
@[legal_auxiliary "第1137条核验对象身份名单，由在场合格见证人与遗嘱人组成"]
def requiredIds (d : Document) : List Nat :=
  d.testator :: qualifiedIds d

/-- 第 1137 条录音录像遗嘱核验。

- `none`：在场名单身份重复、遗嘱人混入见证人名单，或遗嘱人/在场合格见证人的
  姓名或肖像记录事实未定，须先核清；
- `some true`：名单一致、年月日齐全、在场合格见证人至少两人，且遗嘱人与每名
  在场合格见证人均已通过姓名或者肖像之一被记录；
- `some false`：名单一致且事实均已确定，但上述必要条件至少一项不满足。
  未在场者即使出现在录音录像记录中，也不计入见证人数、不替代在场者记录。 -/
@[legal_model] def check (d : Document) : Option Bool :=
  if rosterConsistent d = true then
    if (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) then
      none
    else
      some (decide (2 ≤ (qualifiedIds d).length) &&
        hasCompleteYMD d.date &&
        (requiredIds d).all (fun id => decide (recordedStatus d id = .established)))
  else none

/-- 投影到旧 `WillForm.audioVideo` 接口：旧接口只保留合格人数与两粒布尔记录标记。
`wRec` 取全部在场合格见证人均已记录；旧接口无法区分重复身份记录与逐人记录差异。 -/
@[legal_model] def toLegacy (d : Document) : WillForm :=
  .audioVideo (d.present.map Witness.assessed)
    (decide (recordedStatus d d.testator = .established))
    ((qualifiedIds d).all fun id => decide (recordedStatus d id = .established))
    d.date

/-! ## 展开与基本引理 -/

theorem check_eq (d : Document) :
    check d =
      (if (presentIds d).Nodup ∧ d.testator ∉ presentIds d then
        (if (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) then none
         else some (decide (2 ≤ (qualifiedIds d).length) &&
           hasCompleteYMD d.date &&
           (requiredIds d).all (fun id => decide (recordedStatus d id = .established))))
      else none) := by
  simp [check, rosterConsistent]

@[legal_auxiliary "在场合格见证人数与旧模型 countQualifiedWitnesses 的对应"]
theorem length_qualifiedIds (d : Document) :
    (qualifiedIds d).length = countQualifiedWitnesses (d.present.map Witness.assessed) := by
  simp [qualifiedIds, countQualifiedWitnesses, List.filter_map, List.length_map, Function.comp_def]

@[legal_auxiliary "无记录条目时状态为未记录"]
theorem recordedStatusOf_nil (id : Nat) : recordedStatusOf [] id = .negated := rfl

@[legal_auxiliary "单条记录条目按姓名或肖像强 Kleene 析取"]
theorem recordedStatusOf_single (e : RecordingEntry) (id : Nat) :
    recordedStatusOf [e] id =
      if e.personId = id then FactStatus.or .negated (FactStatus.or e.nameRecorded e.likenessRecorded)
      else .negated := by
  simp [recordedStatusOf]

/-- 姓名与肖像可以互相替代：单条记录中记录姓名或记录肖像均使该人员被记录。 -/
@[legal_auxiliary "单条记录中姓名或肖像任一成立即为已记录"]
theorem recordedStatusOf_single_established_iff (e : RecordingEntry) (id : Nat)
    (hid : e.personId = id) :
    recordedStatusOf [e] id = .established ↔
      e.nameRecorded = .established ∨ e.likenessRecorded = .established := by
  simp only [recordedStatusOf_single, hid, if_pos]
  cases e.nameRecorded <;> cases e.likenessRecorded <;> simp [FactStatus.or]

/-- 姓名、肖像均缺时该人员未被记录。 -/
@[legal_auxiliary "单条记录中姓名与肖像均否定即未记录"]
theorem recordedStatusOf_single_negated_iff (e : RecordingEntry) (id : Nat)
    (hid : e.personId = id) :
    recordedStatusOf [e] id = .negated ↔
      e.nameRecorded = .negated ∧ e.likenessRecorded = .negated := by
  simp only [recordedStatusOf_single, hid, if_pos]
  cases e.nameRecorded <;> cases e.likenessRecorded <;> simp [FactStatus.or]

/-! ## 第 1137 条核验的全称刻画 -/

theorem check_none_iff (d : Document) :
    check d = none ↔
      ¬((presentIds d).Nodup ∧ d.testator ∉ presentIds d) ∨
        (((presentIds d).Nodup ∧ d.testator ∉ presentIds d) ∧
          (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) = true) := by
  rw [check_eq]
  by_cases h : (presentIds d).Nodup ∧ d.testator ∉ presentIds d
  · rw [if_pos h]
    by_cases hu : (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) = true
    · simp [h, hu]
    · simp [h, hu]
  · rw [if_neg h]
    simp [h]

theorem check_eq_some_true_iff (d : Document) :
    check d = some true ↔
      (presentIds d).Nodup ∧ d.testator ∉ presentIds d ∧
      2 ≤ (qualifiedIds d).length ∧ hasCompleteYMD d.date = true ∧
      (requiredIds d).all (fun id => decide (recordedStatus d id = .established)) = true ∧
      (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) = false := by
  rw [check_eq]
  by_cases h : (presentIds d).Nodup ∧ d.testator ∉ presentIds d
  · rw [if_pos h]
    by_cases hu : (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) = true
    · simp [h, hu]
    · have hfalse : (requiredIds d).any
          (fun id => decide (recordedStatus d id = .undetermined)) = false := by
        cases hb : (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) <;> simp_all
      simp [h, hu, hfalse, and_assoc]
  · rw [if_neg h]
    simp only [reduceCtorEq, false_iff]
    exact fun hr => h ⟨hr.1, hr.2.1⟩

/-- 通过核验时必有至少两名在场合格见证人，且名单无重复、遗嘱人未混入。 -/
theorem pass_requires_two_qualified_and_clean_roster (d : Document)
    (h : check d = some true) :
    (presentIds d).Nodup ∧ d.testator ∉ presentIds d ∧
      2 ≤ (qualifiedIds d).length := by
  obtain ⟨hnodup, hnotmem, htwo, _⟩ := (check_eq_some_true_iff d).mp h
  exact ⟨hnodup, hnotmem, htwo⟩

/-- 通过核验时遗嘱人必须已通过姓名或肖像之一被记录。 -/
theorem pass_requires_testator_recorded (d : Document) (h : check d = some true) :
    recordedStatus d d.testator = .established := by
  obtain ⟨_, _, _, _, hall, _⟩ := (check_eq_some_true_iff d).mp h
  have hmem : d.testator ∈ requiredIds d := by simp [requiredIds]
  have := (List.all_eq_true.mp hall) d.testator hmem
  simpa using of_decide_eq_true this

/-- 通过核验时每名在场合格见证人均须已通过姓名或肖像之一被记录。 -/
theorem pass_requires_qualified_witness_recorded (d : Document) (h : check d = some true)
    (id : Nat) (hid : id ∈ qualifiedIds d) :
    recordedStatus d id = .established := by
  obtain ⟨_, _, _, _, hall, _⟩ := (check_eq_some_true_iff d).mp h
  have hmem : id ∈ requiredIds d := by simp [requiredIds, hid]
  have := (List.all_eq_true.mp hall) id hmem
  simpa using of_decide_eq_true this

/-- 通过核验时录音录像中年、月、日必须齐全。 -/
theorem pass_requires_complete_ymd (d : Document) (h : check d = some true) :
    hasCompleteYMD d.date = true := by
  obtain ⟨_, _, _, hdate, _⟩ := (check_eq_some_true_iff d).mp h
  exact hdate

/-! ## 身份唯一性、重复记录、未在场者与三态边界 -/

/-- 在场名单重复登记同一身份时返回 `none`；旧接口按重复条目计数仍可通过。 -/
theorem duplicate_witness_identity_conflict :
    let w : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let entries : List RecordingEntry :=
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩]
    let d : Document := ⟨0, [w, w], entries, ⟨some 2026, some 12, some 29⟩⟩
    check d = none ∧ isFormallyValidWill (toLegacy d) = true := by
  decide

/-- 同一见证人的多条录音录像记录不增加见证人数：
只有一名在场合格见证人时，即使录制了多份该人姓名/肖像记录，也不满足两名见证人。 -/
theorem repeated_recording_entries_do_not_add_witness :
    let w : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let entries : List RecordingEntry :=
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨1, .negated, .established⟩, ⟨1, .established, .established⟩]
    let d : Document := ⟨0, [w], entries, ⟨some 2026, some 12, some 29⟩⟩
    check d = some false ∧ (qualifiedIds d).length = 1 := by
  decide

/-- 同一人员姓名与肖像的记录条目重复合并，结果与单条记录一致；同一身份重复记录不改变通过结论。 -/
theorem repeated_recording_entries_same_verdict :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let base : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .negated, .established⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    let dup : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨0, .negated, .established⟩,
       ⟨1, .negated, .established⟩, ⟨1, .established, .established⟩,
       ⟨2, .established, .negated⟩, ⟨2, .negated, .established⟩],
      ⟨some 2026, some 12, some 29⟩⟩
    check base = some true ∧ check dup = some true := by
  decide

/-- 未在场者即使被录入录音录像，也不能替代在场合格见证人，亦不计入见证人数：
在场仅一名合格见证人时，录制遗嘱人与另外两名未在场者仍不通过。 -/
theorem absent_recorded_person_not_counted :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let entries : List RecordingEntry :=
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨2, .established, .negated⟩, ⟨3, .negated, .established⟩]
    let d : Document := ⟨0, [w1], entries, ⟨some 2026, some 12, some 29⟩⟩
    check d = some false ∧ (qualifiedIds d).length = 1 := by
  decide

/-- 两名在场合格见证人中一人未被记录，即使有未在场者被记录，也不通过。 -/
theorem missing_present_witness_cannot_be_replaced :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let entries : List RecordingEntry :=
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨3, .established, .negated⟩, ⟨3, .negated, .established⟩]
    let d : Document := ⟨0, [w1, w2], entries, ⟨some 2026, some 12, some 29⟩⟩
    check d = some false := by
  decide

/-- 遗嘱人与见证人分别记录：只有遗嘱人被记录而见证人未记录时不通过；
在场见证人记录也不能替代遗嘱人本人记录。 -/
theorem testator_and_witness_recorded_separately :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let noW : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    let noT : Document := ⟨0, [w1, w2],
      [⟨1, .established, .negated⟩, ⟨2, .negated, .established⟩],
      ⟨some 2026, some 12, some 29⟩⟩
    check noW = some false ∧ check noT = some false := by
  decide

/-- 遗嘱人混入见证人名单时返回 `none`，不得以遗嘱人自身充当第二名见证人。 -/
theorem testator_in_roster_gives_none :
    let wt : Witness := { id := 0, base := ⟨false, false, false⟩ }
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let d : Document := ⟨0, [wt, w1],
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩],
      ⟨some 2026, some 12, some 29⟩⟩
    check d = none := by
  decide

/-- 姓名与肖像的替代关系：仅姓名、仅肖像、姓名与肖像兼具均可满足记录要求。 -/
theorem name_likeness_substitution :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let byName : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    let byLikeness : Document := ⟨0, [w1, w2],
      [⟨0, .negated, .established⟩, ⟨1, .negated, .established⟩,
       ⟨2, .negated, .established⟩], ⟨some 2026, some 12, some 29⟩⟩
    let mixed : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .negated, .established⟩,
       ⟨2, .established, .established⟩], ⟨some 2026, some 12, some 29⟩⟩
    check byName = some true ∧ check byLikeness = some true ∧ check mixed = some true := by
  decide

/-- 姓名、肖像均缺失时不通过；年月日缺失时不通过。 -/
theorem missing_name_likeness_or_date_rejected :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let noName : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .negated, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    let noDate : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨2, .negated, .established⟩], ⟨some 2026, none, none⟩⟩
    check noName = some false ∧ check noDate = some false := by
  decide

/-- 证据未知：遗嘱人或见证人记录状态为未定时返回 `none`，不当作通过或不通过。 -/
theorem undetermined_record_evidence_gives_none :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let tUnknown : Document := ⟨0, [w1, w2],
      [⟨0, .undetermined, .undetermined⟩, ⟨1, .established, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    let wUnknown : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .undetermined, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    check tUnknown = none ∧ check wUnknown = none := by
  decide

/-- 不合格见证人在场且被记录，不计入合格见证人数：仅一名合格 + 一名继承人见证人不通过。 -/
theorem unqualified_present_witness_not_counted :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let wheir : Witness := { id := 2, base := ⟨false, true, false⟩ }
    let d : Document := ⟨0, [w1, wheir],
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    check d = some false ∧ (qualifiedIds d).length = 1 := by
  decide

/-- 完整通过边界：遗嘱人与两名在场合格见证人均以姓名或肖像被记录且年月日齐全。 -/
theorem baseline_passes :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let w3 : Witness := { id := 3, base := ⟨false, false, false⟩ }
    let d : Document := ⟨0, [w1, w2, w3],
      [⟨0, .established, .negated⟩, ⟨1, .negated, .established⟩,
       ⟨2, .established, .negated⟩, ⟨3, .negated, .established⟩],
      ⟨some 2026, some 12, some 29⟩⟩
    check d = some true ∧ isFormallyValidWill (toLegacy d) = true := by
  decide

/-! ## 与旧 audioVideo 接口的投影关系 -/

/-- 新核验通过必通过旧 `WillForm.audioVideo` 人数与布尔记录检查。 -/
theorem check_pass_implies_legacy_valid (d : Document) (h : check d = some true) :
    isFormallyValidWill (toLegacy d) = true := by
  obtain ⟨_, _, htwo, hdate, hall, _⟩ := (check_eq_some_true_iff d).mp h
  have htotal : 2 ≤ countQualifiedWitnesses (d.present.map Witness.assessed) := by
    rw [← length_qualifiedIds d]; exact htwo
  have htRec : decide (recordedStatus d d.testator = .established) = true := by
    have := (List.all_eq_true.mp hall) d.testator (by simp [requiredIds])
    simpa using this
  have hwRec : ((qualifiedIds d).all fun id =>
      decide (recordedStatus d id = .established)) = true := by
    apply List.all_eq_true.mpr
    intro id hid
    have := (List.all_eq_true.mp hall) id (by simp [requiredIds, hid])
    simpa using this
  simp [toLegacy, isFormallyValidWill, htotal, htRec, hwRec, hdate]

/-- 在名单无冲突且全部所需事实已确定的定义域内，旧接口与新核验通过等价。 -/
theorem legacy_valid_iff_check (d : Document)
    (hclean : (presentIds d).Nodup ∧ d.testator ∉ presentIds d)
    (hdet : (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) = false) :
    isFormallyValidWill (toLegacy d) = true ↔ check d = some true := by
  simp only [toLegacy, isFormallyValidWill, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨htwo, htRec⟩, hwRec⟩, hdate⟩
    rw [check_eq_some_true_iff]
    refine ⟨hclean.1, hclean.2, by rw [length_qualifiedIds d]; exact htwo, hdate, ?_, hdet⟩
    apply List.all_eq_true.mpr
    intro id hid
    simp only [requiredIds, List.mem_cons] at hid
    rcases hid with rfl | hid
    · simpa using htRec
    · simpa using hwRec id hid
  · intro h
    obtain ⟨_, _, htwo, hdate, hall, _⟩ := (check_eq_some_true_iff d).mp h
    have htwo' : 2 ≤ countQualifiedWitnesses (d.present.map Witness.assessed) := by
      rw [← length_qualifiedIds d]; exact htwo
    have htRec : recordedStatus d d.testator = .established := by
      have := (List.all_eq_true.mp hall) d.testator (by simp [requiredIds])
      simpa using this
    have hwRec : ∀ id ∈ qualifiedIds d, recordedStatus d id = .established := by
      intro id hid
      have := (List.all_eq_true.mp hall) id (by simp [requiredIds, hid])
      simpa using this
    refine ⟨⟨⟨htwo', by simpa using htRec⟩, ?_⟩, hdate⟩
    exact hwRec

/-- 身份冲突与重复记录使新核验为 `none`，而旧接口只按重复条目计人数仍判通过；
故旧接口的通过不能推出新核验通过。 -/
theorem duplicate_identity_same_old_verdict :
    let w : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let entries : List RecordingEntry :=
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩]
    let d : Document := ⟨0, [w, w], entries, ⟨some 2026, some 12, some 29⟩⟩
    isFormallyValidWill (toLegacy d) = true ∧ check d = none := by
  decide

/-- 旧接口把见证人记录压缩为单一布尔值；同一份名单下，新模型若发现某名在场合格
见证人记录未定，可返回 `none` 而旧接口布尔值无法表达待核状态。 -/
theorem legacy_boolean_cannot_express_pending :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let d : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .undetermined, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    check d = none ∧
      isFormallyValidWill (toLegacy d) = false := by
  decide

/-! ## 法源绑定与第 1137 条 NormVerify 投影 -/

section LegalBinding

open CnLaw.LawSource

@[legal_source] def civil1137 : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1137, "1"⟩,
   "以录音录像形式立的遗嘱，应当有两个以上见证人在场见证。遗嘱人和见证人应当在录音录像中记录其姓名或者肖像，以及年、月、日。"⟩

@[legal_model] def audioVideoWillBinding :
    LegalModel ((Document → Option Bool) × (Document → WillForm) ×
      (Document → Nat → FactStatus)) :=
  LegalModel.literal civil1137
    "第1137条要求以录音录像形式立遗嘱时两个以上见证人在场见证，遗嘱人和见证人在录音录像中记录其姓名或者肖像，以及年、月、日。"
    "在场见证人身份、见证资格与利害关系由外部核定并复用第1140条与继承编解释（一）第24条；录音录像记录按身份编号逐人核验姓名或者肖像替代关系。名单身份重复、遗嘱人混入名单或记录事实未定时返回 none 待核清；未在场者、重复记录及不合格见证人不计入人数，也不替代在场合格见证人的记录。录音录像真实性、年月日真实性及遗嘱最终效力不在此判定。"
    (check, toLegacy, recordedStatus)
    (methods := [.literal, .systematic])
    (externalFacts := ["遗嘱人、在场者、录音录像中出现人员及签名/出场身份归属；录音录像的真实性、完整性及剪辑鉴定；见证人的行为能力、继承人或者受遗赠人身份及利害关系；录音录像中记录的年月日真实性。"])

/-- 《民法典》第 1137 条录音录像遗嘱形式要件的规范要素。 -/
@[legal_model, legal_non_action]
inductive Art1137NormClause where
  | audioVideoForm
  | twoWitnessesPresent
  | testatorAndWitnessesRecordNameOrLikeness
  | recordYMD
  deriving DecidableEq, Repr

@[legal_model] def art1137Clauses : LegalModel (List Art1137NormClause) :=
  audioVideoWillBinding.withExpected
    [.audioVideoForm, .twoWitnessesPresent,
     .testatorAndWitnessesRecordNameOrLikeness, .recordYMD]
    "第1137条明列录音录像遗嘱四项形式要件：录音录像形式、两个以上见证人在场见证、遗嘱人和见证人在录音录像中记录姓名或者肖像、记录年月日。"
    "对应全国库第1137条第1款义务记录。"

@[legal_model] def art1137Mapping : EnumerationMapping art1137Clauses :=
  art1137Clauses.mapAtoms
    [("以录音录像形式立的遗嘱", .audioVideoForm),
     ("应当有两个以上见证人在场见证", .twoWitnessesPresent),
     ("遗嘱人和见证人应当在录音录像中记录其姓名或者肖像", .testatorAndWitnessesRecordNameOrLikeness),
     ("以及年、月、日", .recordYMD)]

@[norm_projection] def art1137Projection : EnumerationProjection art1137Clauses :=
  art1137Mapping.statement .duty "遗嘱人、见证人"
    (quantityConstraint := some "两个以上见证人")
    (decode := fun text => do
      guard (text == "以录音录像形式立的遗嘱，应当有两个以上见证人在场见证。遗嘱人和见证人应当在录音录像中记录其姓名或者肖像，以及年、月、日")
      some [.audioVideoForm, .twoWitnessesPresent,
        .testatorAndWitnessesRecordNameOrLikeness, .recordYMD])

end LegalBinding

end CnLaw.Semantics.AudioVideoWillRecording

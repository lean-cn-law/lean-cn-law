import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国特种设备安全法》第62至67条的监督检查程序
2013-06-29 通过，2014-01-01 施行。依次核对指令、报告、重复要求、检查程序与保密。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html

各入口首参核对本条主体及适用场景，范围外或未核定均返回未定。
其余事实依三值逻辑组合。否定仅针对所问条件，不推断行政行为效力或责任。
-/

namespace CnLaw.Semantics.SpecialEquipment.Supervision
open CnLaw CnLaw.Organization

/-- 第62条第1款。依法履职的监管部门。违规整体外核，输出依次为书面指令与随后补发义务，不计算间隔。 -/
@[legal_model] def directive :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 62 "1"
        "负责特种设备安全监督管理的部门在依法履行职责过程中，发现违反本法规定和安全技术规范要求的行为或者特种设备存在事故隐患时，应当以书面形式发出特种设备安全监察指令，责令有关单位及时采取措施予以改正或者消除事故隐患。紧急情况下要求有关单位采取紧急处置措施的，应当随后补发特种设备安全监察指令。"
     methods := [.literal]
     conclusion := "发现规定的违规行为或事故隐患触发书面指令。紧急情况下已要求紧急处置另触发随后补发。"
     scopeNote := "依法履职的监管部门。违规整体外核，输出依次为书面指令与随后补发义务，不计算间隔。"
     externalFacts := ["各项事实由外部核定，证据不足用未定。"] },
   fun actor breach hazard emergency requested =>
     if actor = .established then
       (breach.or hazard, emergency.and requested)
     else (.undetermined, .undetermined)⟩

theorem directive_written_test (b h e r : FactStatus) :
    ((directive.expected .established b h e r).1 = .established ↔
      b = .established ∨ h = .established) ∧
    ((directive.expected .established b h e r).1 = .negated ↔
      b = .negated ∧ h = .negated) := by
  change (b.or h = _ ↔ _) ∧ (b.or h = _ ↔ _)
  cases b <;> cases h <;> decide

theorem directive_reissue_test (b h e r : FactStatus) :
    ((directive.expected .established b h e r).2 = .established ↔
      e = .established ∧ r = .established) ∧
    ((directive.expected .established b h e r).2 = .negated ↔
      e = .negated ∨ r = .negated) := by
  change (e.and r = _ ↔ _) ∧ (e.and r = _ ↔ _)
  cases e <;> cases r <;> decide

/-- 第63条第1款。首参核双方监管部门及依法履职场景。分别核上报与接报处理义务，不评价实际处置。 -/
@[legal_model] def escalation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 63 "1"
        "负责特种设备安全监督管理的部门在依法履行职责过程中，发现重大违法行为或者特种设备存在严重事故隐患时，应当责令有关单位立即停止违法行为、采取措施消除事故隐患，并及时向上级负责特种设备安全监督管理的部门报告。接到报告的负责特种设备安全监督管理的部门应当采取必要措施，及时予以处理。"
     methods := [.literal]
     conclusion := "重大违法或严重隐患触发及时上报。上级及时处理取决于实际接报，不能从应报推定。"
     scopeNote := "首参核双方监管部门及依法履职场景。分别核上报与接报处理义务，不评价实际处置。"
     externalFacts := ["各项事实由外部核定，证据不足用未定。"] },
   fun actor major serious received =>
     if actor = .established then
       (major.or serious, received)
     else (.undetermined, .undetermined)⟩

theorem escalation_report_test (m h r : FactStatus) :
    ((escalation.expected .established m h r).1 = .established ↔
      m = .established ∨ h = .established) ∧
    ((escalation.expected .established m h r).1 = .negated ↔
      m = .negated ∧ h = .negated) ∧
    (escalation.expected .established m h r).2 = r := by
  cases m <;> cases h <;> cases r <;> decide

/-- 已发现隐患且无重大违法，改变严重程度只改变上报条件。 -/
theorem hazard_directive_escalation (e r h : FactStatus) :
    directive.expected .established .negated .established e r =
      (.established, e.and r) ∧
    escalation.expected .established .negated h .undetermined =
      (h, .undetermined) := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- 第64条第1款。地方监管部门。就同一生产单位的许可、同一设备的检验分别核重复要求禁令。 -/
@[legal_model] def repeatBan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 64 "1"
        "地方各级人民政府负责特种设备安全监督管理的部门不得要求已经依照本法规定在其他地方取得许可的特种设备生产单位重复取得许可，不得要求对已经依照本法规定在其他地方检验合格的特种设备重复进行检验。"
     methods := [.literal]
     conclusion := "两项禁止分别要求本法下已取得许可或检验合格，并且相应结果来自其他地方。"
     scopeNote := "地方监管部门。就同一生产单位的许可、同一设备的检验分别核重复要求禁令。"
     externalFacts := ["各项事实由外部核定，证据不足用未定。"] },
   fun actor licensed elsewhereLicensed passed elsewherePassed =>
     if actor = .established then
       (licensed.and elsewhereLicensed, passed.and elsewherePassed)
     else (.undetermined, .undetermined)⟩

theorem repeat_ban_components (l a p b : FactStatus) :
    ((repeatBan.expected .established l a p b).1 = .established ↔
      l = .established ∧ a = .established) ∧
    ((repeatBan.expected .established l a p b).2 = .established ↔
      p = .established ∧ b = .established) := by
  exact ⟨FactStatus.and_eq_established_iff l a, FactStatus.and_eq_established_iff p b⟩

theorem repeat_ban_negated_iff (l a p b : FactStatus) :
    ((repeatBan.expected .established l a p b).1 = .negated ↔
      l = .negated ∨ a = .negated) ∧
    ((repeatBan.expected .established l a p b).2 = .negated ↔
      p = .negated ∨ b = .negated) := by
  have neg (x y : FactStatus) :
      x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  exact ⟨neg l a, neg p b⟩

theorem repeat_ban_undetermined_iff (l a p b : FactStatus) :
    ((repeatBan.expected .established l a p b).1 = .undetermined ↔
      l ≠ .negated ∧ a ≠ .negated ∧ (l = .undetermined ∨ a = .undetermined)) ∧
    ((repeatBan.expected .established l a p b).2 = .undetermined ↔
      p ≠ .negated ∧ b ≠ .negated ∧ (p = .undetermined ∨ b = .undetermined)) := by
  have pending (x y : FactStatus) :
      x.and y = .undetermined ↔
        x ≠ .negated ∧ y ≠ .negated ∧ (x = .undetermined ∨ y = .undetermined) := by
    cases x <;> cases y <;> decide
  exact ⟨pending l a, pending p b⟩

-- 只确认异地检验合格或只确认异地许可，另一项均待核。把未知结果当成否定会分别破坏这两个等式。
example : repeatBan.expected .established .undetermined .undetermined .established .established =
    (.undetermined, .established) := rfl

example : repeatBan.expected .established .established .established .undetermined .undetermined =
    (.established, .undetermined) := rfl

theorem repeat_ban_locality (a b : FactStatus) :
    repeatBan.expected .established .established a .established b = (a, b) := by
  cases a <;> cases b <;> rfl

/-- 第65条第3款。监管部门实施安全监督检查。人数只计参加的安全监察人员，另核是否按要求出示有效执法证件。 -/
@[legal_model] def team :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 65 "3"
        "负责特种设备安全监督管理的部门实施安全监督检查时，应当有二名以上特种设备安全监察人员参加，并出示有效的特种设备安全行政执法证件。"
     methods := [.literal]
     conclusion := "二名以上含二名，人数和有效证件出示均为必要条件。"
     scopeNote := "监管部门实施安全监督检查。人数只计参加的安全监察人员，另核是否按要求出示有效执法证件。"
     externalFacts := ["各项事实由外部核定，证据不足用未定。"] },
   fun actor count shown =>
     if actor = .established then
       (match count with
        | none => FactStatus.undetermined
        | some n => FactStatus.ofBool (decide (2 ≤ n))).and shown
     else .undetermined⟩

theorem inspection_team_threshold (n : Nat) (v : FactStatus) :
    team.expected .established (some n) v =
      if n < 2 then .negated else v := by
  by_cases h : 2 ≤ n
  · simp [team, h, Nat.not_lt.mpr h, FactStatus.ofBool, FactStatus.established_and]
  · simp [team, h, Nat.lt_of_not_ge h, FactStatus.ofBool]
    rfl

theorem inspection_team_neighbors (v : FactStatus) :
    team.expected .established (some 1) v = .negated ∧
    team.expected .established (some 2) v = v ∧
    team.expected .established (some 3) v = v := by
  cases v <;> decide

theorem inspection_count_missing (v : FactStatus) :
    team.expected .established none v =
      if v = .negated then .negated else .undetermined := by
  cases v <;> decide

/-- 第66条第1款。本条监督检查。记录完整性整体外核。同次签字与拒签均报成立视为冲突。第二项只核监察人员记载义务。 -/
@[legal_model] def filing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 66 "1"
        "负责特种设备安全监督管理的部门对特种设备生产、经营、使用单位和检验、检测机构实施监督检查，应当对每次监督检查的内容、发现的问题及处理情况作出记录，并由参加监督检查的特种设备安全监察人员和被检查单位的有关负责人签字后归档。被检查单位的有关负责人拒绝签字的，特种设备安全监察人员应当将情况记录在案。"
     methods := [.literal]
     conclusion := "普通归档前须完成记录且双方签字。拒签另触发记载义务，不代替签字。"
     scopeNote := "本条监督检查。记录完整性整体外核。同次签字与拒签均报成立视为冲突。第二项只核监察人员记载义务。"
     externalFacts := ["各项事实由外部核定，证据不足用未定。"] },
   fun actor recorded inspectors headSigned refused =>
     if actor = .established then
       if headSigned = .established ∧ refused = .established then
         (.undetermined, .undetermined)
       else (recorded.and (inspectors.and headSigned), refused)
     else (.undetermined, .undetermined)⟩

theorem filing_without_refusal (d i h : FactStatus) :
    ((filing.expected .established d i h .negated).1 = .established ↔
      d = .established ∧ i = .established ∧ h = .established) ∧
    ((filing.expected .established d i h .negated).1 = .negated ↔
      d = .negated ∨ i = .negated ∨ h = .negated) := by
  cases d <;> cases i <;> cases h <;> decide

theorem inspection_refusal_record (d i : FactStatus) :
    filing.expected .established d i .negated .established = (.negated, .established) ∧
    filing.expected .established d i .established .established =
      (.undetermined, .undetermined) := by
  cases d <;> cases i <;> decide

theorem filing_components_of_no_conflict (d i h r : FactStatus)
    (consistent : ¬ (h = .established ∧ r = .established)) :
    (filing.expected .established d i h r).1 = d.and (i.and h) ∧
    (filing.expected .established d i h r).2 = r := by
  simp [filing, consistent]

-- 记录、签字齐全时，无拒签不能触发记载义务。拒签未明也不改变普通归档条件。
example : filing.expected .established .established .established .established .negated =
    (.established, .negated) := rfl

example : filing.expected .established .established .established .established .undetermined =
    (.established, .undetermined) := rfl

-- 负责人签字待核、拒签已确认，普通归档仍待核，拒签记载义务不能漏掉。
example : filing.expected .established .established .established .undetermined .established =
    (.undetermined, .established) := rfl

/-- 第67条第1款。监管部门及其工作人员。只问本句保密义务。 -/
@[legal_model] def confidentiality :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 67 "1"
        "对履行职责过程中知悉的商业秘密负有保密义务。"
     methods := [.literal]
     conclusion := "须为商业秘密且在履职过程中知悉，单有秘密属性不足。"
     scopeNote := "监管部门及其工作人员。只问本句保密义务。"
     externalFacts := ["各项事实由外部核定，证据不足用未定。"] },
   fun actor tradeSecret onDuty =>
     if actor = .established then
       tradeSecret.and onDuty
     else .undetermined⟩

theorem supervision_secrecy_test (s d : FactStatus) :
    (confidentiality.expected .established s d = .established ↔
      s = .established ∧ d = .established) ∧
    (confidentiality.expected .established s d = .negated ↔
      s = .negated ∨ d = .negated) := by
  cases s <;> cases d <;> decide

theorem supervision_scope_guard (a b c d e : FactStatus) (n : Option Nat)
    (ha : a ≠ .established) :
    directive.expected a b c d e = (.undetermined, .undetermined) ∧
    escalation.expected a b c d = (.undetermined, .undetermined) ∧
    repeatBan.expected a b c d e = (.undetermined, .undetermined) ∧
    team.expected a n b = .undetermined ∧
    filing.expected a b c d e = (.undetermined, .undetermined) ∧
    confidentiality.expected a b c = .undetermined := by
  simp [directive, escalation, repeatBan, team, filing, confidentiality, ha]

-- 按条文顺序锁定主引和全部辅引位置。
example :
    [directive.reading, escalation.reading, repeatBan.reading, team.reading,
     filing.reading, confidentiality.reading].map (fun r =>
      let pos := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
      (pos r.source, r.supporting.map fun x => pos x.source)) =
    [((62, "1"), []), ((63, "1"), []), ((64, "1"), []), ((65, "3"), []),
     ((66, "1"), []), ((67, "1"), [])] := rfl

end CnLaw.Semantics.SpecialEquipment.Supervision

import CnLaw.Semantics.Social.WorkplaceSafety.InspectionReports
import CnLaw.Semantics.Social.AccidentOversight.RescueAndAccountability

/-!
# 《中华人民共和国安全生产法》举报处理、处罚公开与事故调查
2021-09-01 施行的修正文本。2026-11-06 修改决定未涉及所引条款。
https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml

第78条第2款只核处罚公开期限。第73条补充受理后核实与一般核查的区别。
第87条并列事故单位与行政部门的责任调查，第88条沿用既有禁令判断，
证明事故尚未定性时禁令仍可触发。证据冲突未解填未定。
-/

namespace CnLaw.Semantics.SafetyOversight.ReportsAndInquiry
open CnLaw.Semantics.WorkplaceSafety CnLaw.Semantics.AccidentOversight
open CnLaw CnLaw.Organization

/-- 主干 complaint 的 investigated 只问是否完成核查。这里的 verified 还限定在受理之后，
两者都不要求举报内容属实。下文比较同一组三态编码，不从前一事实推出后一事实。 -/
@[legal_model] def writtenRecord :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 73 "1"
        "受理的举报事项经调查核实后，应当形成书面材料"
     methods := [.literal]
     conclusion := "受理后又经调查核实，才触发形成书面材料的义务。"
     scopeNote := "核实指完成调查核实程序，不要求举报属实。未受理却称已完成受理后核实，留待查证。"
     externalFacts := ["监管职责、已受理、其后完成调查核实。"] },
   fun regulator accepted verified =>
     if regulator = .established then
       if accepted = .negated ∧ verified = .established then .undetermined
       else accepted.and verified
     else .undetermined⟩

theorem safety_record_stages (r a v : FactStatus) :
    (writtenRecord.expected r a v = .established ↔
      r = .established ∧ a = .established ∧ v = .established) ∧
    (writtenRecord.expected r a v = .negated ↔
      r = .established ∧ ((a = .negated ∧ v ≠ .established) ∨ v = .negated)) := by
  cases r <;> cases a <;> cases v <;> decide

/-- 同码对照。否认受理却确认受理后核实时须待核，其他编码与主干第一项相同。
是否转交的两个输入对这一比较没有影响。 -/
theorem safety_record_after_acceptance (r a v o n : FactStatus) :
    writtenRecord.expected r a v =
      if a = .negated ∧ v = .established then .undetermined
      else (InspectionReports.complaint.expected r a v o n).1 := by
  cases r <;> cases a <;> cases v <;> rfl

example :
    writtenRecord.expected .established .negated .established = .undetermined ∧
    (InspectionReports.complaint.expected .established .negated .established
      .undetermined .undetermined).1 = .negated := by decide

/-- 单查七个工作日的上限，输入为公示前已完整经过的工作日数。 -/
@[legal_model] def withinPublicationLimit (n : Nat) : FactStatus :=
  .ofBool (decide (n < 7))

/-- 固定已有处罚决定。计数从决定次日起至公示前一日，按适用工作日历核定。
当前公示日不计入已过工作日，因此第七个工作日当天仍在期限内。 -/
@[legal_model] def publication :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 78 "2"
        "负有安全生产监督管理职责的部门应当加强对生产经营单位行政处罚信息的及时归集、共享、应用和公开，对生产经营单位作出处罚决定后七个工作日内在监督管理部门公示系统予以公开曝光，强化对违法失信生产经营单位及其有关从业人员的社会监督，提高全社会安全生产诚信水平。"
     methods := [.literal]
     conclusion := "对生产经营单位作出处罚决定后在监管公示系统曝光，公示前已过七个完整工作日即超期。"
     scopeNote := "只查已公示事件的时间，不从无计数推断未公示。时序被否定却已过正数工作日时待核。"
     externalFacts := ["监管职责、公示是否在该决定之后、此前已过的完整工作日数。"] },
   fun regulator afterDecision elapsed =>
     if regulator = .established then
       match elapsed with
       | none => afterDecision.and .undetermined
       | some n =>
         if afterDecision = .negated ∧ n ≠ 0 then .undetermined
         else afterDecision.and (withinPublicationLimit n)
     else .undetermined⟩

theorem safety_publication_window (r a : FactStatus) (n : Nat) :
    (publication.expected r a (some n) = .established ↔
      r = .established ∧ a = .established ∧ n ≤ 6) ∧
    (publication.expected r a (some n) = .negated ↔
      r = .established ∧ ((a = .negated ∧ n = 0) ∨ (a ≠ .negated ∧ 7 ≤ n))) := by
  by_cases z : n = 0
  · subst n
    cases r <;> cases a <;> decide
  by_cases h : n < 7
  · have le : n ≤ 6 := by omega
    cases r <;> cases a <;> simp [publication, withinPublicationLimit, z, h, le, Nat.not_le.mpr h, FactStatus.ofBool] <;> decide
  · have ge : 7 ≤ n := by omega
    cases r <;> cases a <;> simp [publication, withinPublicationLimit, z, h, ge, show ¬ n ≤ 6 by omega, FactStatus.ofBool] <;> decide

theorem safety_publication_missing (r a : FactStatus) :
    publication.expected r a none =
      if r = .established ∧ a = .negated then .negated else .undetermined := by
  cases r <;> cases a <;> decide

/-- 第六、七、八个工作日分别已有五、六、七个完整工作日过去。 -/
theorem safety_publication_edges (a : FactStatus) (ha : a ≠ .negated) :
    publication.expected .established a (some 0) = a ∧
    publication.expected .established a (some 5) = a ∧
    publication.expected .established a (some 6) = a ∧
    publication.expected .established a (some 7) = .negated ∧
    publication.expected .established a (some 8) = .negated := by
  cases a <;> first | contradiction | decide

/-- 未知的完整判据覆盖缺计数、时序冲突和主体待核。零日且时序被否时仍为否。 -/
theorem safety_publication_pending (r a : FactStatus) (elapsed : Option Nat) :
    publication.expected r a elapsed = .undetermined ↔
      r ≠ .established ∨
        match elapsed with
        | none => a ≠ .negated
        | some n => (a = .negated ∧ 0 < n) ∨ (a = .undetermined ∧ n ≤ 6) := by
  cases elapsed with
  | none => rw [safety_publication_missing]; cases r <;> cases a <;> decide
  | some n =>
    obtain ⟨yes, no⟩ := safety_publication_window r a n
    generalize publication.expected r a (some n) = result at *
    cases result <;> cases r <;> cases a <;> simp_all <;> omega

example (n : Nat) :
    publication.expected .established .negated (some (n + 1)) = .undetermined :=
  (safety_publication_pending _ _ _).2 (Or.inr (Or.inl ⟨rfl, Nat.zero_lt_succ n⟩))

@[legal_model] def responsibility :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 87 "1"
        "生产经营单位发生生产安全事故，经调查确定为责任事故的，除了应当查明事故单位的责任并依法予以追究外，还应当查明对安全生产的有关事项负有审查批准和监督职责的行政部门的责任"
     methods := [.literal]
     conclusion := "对生产经营单位发生的生产安全事故，经调查确定为责任事故后，既须查明事故单位责任并依法追究，又须查明负有相应职责的行政部门责任。"
     scopeNote := "固定已发生该类事故。第二项只查指定部门，不推定失职或渎职。"
     externalFacts := ["经调查确定为责任事故、该行政部门对有关事项负有审查批准和监督职责。"] },
   fun finding department =>
     (finding, if department = .established then finding else .undetermined)⟩

theorem safety_parallel_inquiries (f d : FactStatus) :
    (responsibility.expected f d).1 = f ∧
    ((responsibility.expected f d).2 = .established ↔
      f = .established ∧ d = .established) ∧
    ((responsibility.expected f d).2 = .negated ↔
      f = .negated ∧ d = .established) := by
  cases f <;> cases d <;> decide

/-- 单位侧只取事故定性。部门侧复用主干的调查入口，任意失职证据均不改变入口。 -/
theorem safety_unit_and_department (f d misconduct : FactStatus) :
    responsibility.expected f d =
      (f, (RescueAndAccountability.inquiry.expected d f misconduct).1) := by
  cases d <;> rfl

example : responsibility.expected .established .undetermined =
    (.established, .undetermined) := by rfl

/-- 定性待核时，两项责任调查均待核。依法调查中的两种行为按第88条独立判断。
仅阻挠与仅干涉都命中，两者皆无才否定，余下证据不足的组合待核。 -/
theorem safety_protection_pending (d b i : FactStatus) :
    responsibility.expected .undetermined d = (.undetermined, .undetermined) ∧
    RescueAndAccountability.obstruction.expected .established b i =
      (if b = .established ∨ i = .established then .established
       else if b = .negated ∧ i = .negated then .negated else .undetermined) := by
  rw [RescueAndAccountability.obstruction_either_act]
  cases d <;> cases b <;> cases i <;> decide

/-- 尚未定性也不能干涉依法开展的事故调查。 -/
theorem safety_inquiry_before_finding (d b : FactStatus) :
    responsibility.expected .undetermined d = (.undetermined, .undetermined) ∧
    RescueAndAccountability.obstruction.expected .established b .established = .established := by
  have h := safety_protection_pending d b .established
  simp only [eq_self, or_true, ite_true] at h
  exact h

-- 核对本模块主引及跨条证明所用禁令的条款位置。
example :
    [writtenRecord.reading, publication.reading, responsibility.reading,
     RescueAndAccountability.obstruction.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(73, "1"), (78, "2"), (87, "1"), (88, "1")] := by rfl

end CnLaw.Semantics.SafetyOversight.ReportsAndInquiry

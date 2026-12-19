import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国安全生产法》举报处理、处罚公开与事故调查
2021-09-01 施行的修正文本。2026-11-06 修改决定未涉及所引条款。
https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml

第73至76条分查举报办理、权利、义务与奖励。第78条只核处罚公开期限。
第87、88条分查责任调查与禁止干扰。各规则独立取同一事项的事实，
不从举报推定已经受理、发生事故或作出处罚。证据冲突未解填未定。
否定只针对所问条件。主体不符或不明时不作个案结论。
-/

namespace CnLaw.Semantics.SafetyOversight.ReportsAndInquiry
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.LocalOrgans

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

@[legal_model] def referral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 73 "1"
        "对不属于本部门职责，需要由其他有关部门进行调查处理的，转交其他有关部门处理。"
     methods := [.literal]
     conclusion := "转交须同时查明职责范围外和需其他有关部门调查处理。"
     scopeNote := "不以已完成调查核实为条件。"
     externalFacts := ["监管部门身份、本部门职责、其他部门调查处理的必要性。"] },
   fun regulator own other =>
     if regulator = .established then own.not.and other else .undetermined⟩

@[legal_model] def deathInquiry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 73 "2"
        "涉及人员死亡的举报事项，应当由县级以上人民政府组织核查处理。"
     methods := [.literal]
     conclusion := "涉及死亡的举报由县级以上人民政府组织核查处理，含县级。"
     scopeNote := "不要求已定性为责任事故。"
     externalFacts := ["政府层级、举报事项、是否涉及人员死亡。"] },
   fun government complaint death =>
     if government = .established then complaint.and death else .undetermined⟩

theorem safety_record_stages (r a v : FactStatus) :
    (writtenRecord.expected r a v = .established ↔
      r = .established ∧ a = .established ∧ v = .established) ∧
    (writtenRecord.expected r a v = .negated ↔
      r = .established ∧ ((a = .negated ∧ v ≠ .established) ∨ v = .negated)) := by
  cases r <;> cases a <;> cases v <;> decide

theorem safety_referral_conditions (r o n : FactStatus) :
    (referral.expected r o n = .established ↔
      r = .established ∧ o = .negated ∧ n = .established) ∧
    (referral.expected r o n = .negated ↔
      r = .established ∧ (o = .established ∨ n = .negated)) := by
  cases r <;> cases o <;> cases n <;> decide

theorem safety_death_review (g c d : FactStatus) :
    (deathInquiry.expected g c d = .established ↔
      g = .established ∧ c = .established ∧ d = .established) ∧
    (deathInquiry.expected g c d = .negated ↔
      g = .established ∧ (c = .negated ∨ d = .negated)) := by
  cases g <;> cases c <;> cases d <;> decide

@[legal_model] def reportRight :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 74 "1"
        "任何单位或者个人对事故隐患或者安全生产违法行为，均有权向负有安全生产监督管理职责的部门报告或者举报。"
     methods := [.literal]
     conclusion := "任何单位或者个人就任一事项均可向监管部门报告或者举报。"
     scopeNote := "固定报告人为单位或个人，不要求隐患重大。"
     externalFacts := ["受报部门监管职责、所报事项涉及隐患或违法的分别认定。"] },
   fun regulator hazard violation =>
     if regulator = .established then hazard.or violation else .undetermined⟩

theorem safety_right_either_ground (r h v : FactStatus) :
    (reportRight.expected r h v = .established ↔
      r = .established ∧ (h = .established ∨ v = .established)) ∧
    (reportRight.expected r h v = .negated ↔
      r = .established ∧ h = .negated ∧ v = .negated) := by
  cases r <;> cases h <;> cases v <;> decide

/-- 两类基层群众性自治组织，分别按原文名称关联。 -/
@[legal_model, legal_non_action] inductive Committee where
  | residents
  | villagers
  deriving DecidableEq

@[legal_model] def committees :
    LegalModel (List Committee) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 75 "1"
        "居民委员会、村民委员会"
     methods := [.literal]
     conclusion := "两类委员会均为报告义务主体。"
     scopeNote := "仅列身份，不确定具体辖区。" },
   [.residents, .villagers]⟩

@[legal_model] def committeeNames : LegalModel.EnumerationMapping committees :=
  { entries := [("居民委员会", [.residents]), ("村民委员会", [.villagers])] }

@[legal_model, legal_organization_use] def committeeRefs :
    OrganizationReferences committeeNames :=
  ⟨fun
    | .residents => some (.organizationType residentCommitteeType)
    | .villagers => some (.organizationType villageCommitteeType)⟩

/-- 只有核定唯一列名身份才填入，其他情况填 none。发现事实包含发现主体和生产经营单位的对应关系。 -/
@[legal_model] def localDuty :
    LegalModel (Option Committee → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 75 "1"
        "居民委员会、村民委员会发现其所在区域内的生产经营单位存在事故隐患或者安全生产违法行为时，应当向当地人民政府或者有关部门报告。"
     methods := [.literal]
     supporting := [⟨committees.reading.source, .relatedProvision, "核对本款列名的报告主体。"⟩]
     conclusion := "任一列名委员会发现辖区内生产经营单位存在任一种情形即应向当地人民政府或者有关部门报告。"
     scopeNote := "只核义务触发，不推断已报告。"
     externalFacts := ["两类委员会身份、单位位于辖区、分别发现隐患或违法。"] },
   fun identity inArea hazard violation =>
     if identity.any (fun c => committees.expected.contains c) then
       inArea.and (hazard.or violation)
     else .undetermined⟩

theorem safety_local_discovery (i : Option Committee) (l h v : FactStatus) :
    (localDuty.expected i l h v = .established ↔
      i ≠ none ∧
      l = .established ∧ (h = .established ∨ v = .established)) ∧
    (localDuty.expected i l h v = .negated ↔
      i ≠ none ∧
      (l = .negated ∨ (h = .negated ∧ v = .negated))) := by
  cases i with
  | none => cases l <;> cases h <;> cases v <;> decide
  | some c => cases c <;> cases l <;> cases h <;> cases v <;> decide

theorem safety_committee_unconfirmed (l h v : FactStatus) :
    localDuty.expected none l h v = .undetermined := by rfl

@[legal_model] def reward :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 76 "1"
        "县级以上各级人民政府及其有关部门对报告重大事故隐患或者举报安全生产违法行为的有功人员，给予奖励。"
     methods := [.literal]
     conclusion := "报告重大事故隐患或举报安全生产违法行为，还须有功才由县级以上各级人民政府及其有关部门给予奖励。"
     scopeNote := "不判具体奖励办法和金额。"
     externalFacts := ["奖励主体、报告重大隐患、举报违法、该事项有功。"] },
   fun authority major unlawful merit =>
     if authority = .established then (major.or unlawful).and merit else .undetermined⟩

theorem safety_merit_required (a m u p : FactStatus) :
    (reward.expected a m u p = .established ↔
      a = .established ∧ (m = .established ∨ u = .established) ∧ p = .established) ∧
    (reward.expected a m u p = .negated ↔
      a = .established ∧ ((m = .negated ∧ u = .negated) ∨ p = .negated)) := by
  cases a <;> cases m <;> cases u <;> cases p <;> decide

/-- 仅报告一般隐患，即使有功也缺少本条列明的奖励事由。 -/
theorem safety_ordinary_hazard (p : FactStatus) :
    reportRight.expected .established .established .negated = .established ∧
    reward.expected .established .negated .negated p = .negated := by
  cases p <;> decide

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

@[legal_model] def obstruction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 88 "1"
        "任何单位和个人不得阻挠和干涉对事故的依法调查处理。"
     methods := [.literal]
     conclusion := "任何单位和个人对依法调查处理事故的阻挠、干涉分别受禁止，任一即可命中。"
     scopeNote := "核对行为是否落入本条，不推断其他行为合法。"
     externalFacts := ["依法调查处理、阻挠行为、干涉行为。"] },
   fun lawful block interfere =>
     lawful.and (block.or interfere)⟩

theorem safety_inquiry_protection (l b i : FactStatus) :
    (obstruction.expected l b i = .established ↔
      l = .established ∧ (b = .established ∨ i = .established)) ∧
    (obstruction.expected l b i = .negated ↔
      l = .negated ∨ (b = .negated ∧ i = .negated)) := by
  cases l <;> cases b <;> cases i <;> decide

/-- 尚未定性也不能干涉依法开展的事故调查。 -/
theorem safety_inquiry_before_finding (d b : FactStatus) :
    responsibility.expected .undetermined d = (.undetermined, .undetermined) ∧
    obstruction.expected .established b .established = .established := by
  cases d <;> cases b <;> decide

example : referral.expected .established .negated .established = .established ∧
    deathInquiry.expected .established .established .established = .established ∧
    writtenRecord.expected .established .established .undetermined = .undetermined := by
  decide

example :
    (committeeRefs.referent .residents, committeeRefs.referent .villagers) =
      (some (.organizationType residentCommitteeType), some (.organizationType villageCommitteeType)) := by
  rfl

-- 逐一锁定主引与辅引的条款位置。
example :
    [writtenRecord.reading,
     referral.reading,
     deathInquiry.reading,
     reportRight.reading,
     committees.reading,
     localDuty.reading,
     reward.reading,
     publication.reading,
     responsibility.reading,
     obstruction.reading].map
      (fun r => ((r.source.provision.article, r.source.provision.paragraph),
        r.supporting.map fun t => (t.source.provision.article, t.source.provision.paragraph))) =
    [((73, "1"), []),
     ((73, "1"), []),
     ((73, "2"), []),
     ((74, "1"), []),
     ((75, "1"), []),
     ((75, "1"), [(75, "1")]),
     ((76, "1"), []),
     ((78, "2"), []),
     ((87, "1"), []),
     ((88, "1"), [])] := by rfl

end CnLaw.Semantics.SafetyOversight.ReportsAndInquiry

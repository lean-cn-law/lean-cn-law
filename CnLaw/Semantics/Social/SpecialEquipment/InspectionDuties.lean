import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国特种设备安全法》第51至56条 · 检验检测中的分工
2013-06-29 通过并公布，2014-01-01 施行。沿用本法主干模块的施行日版别键。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html

依次查人员执业、工作规范、隐患报告、受检方配合、保密和投诉。
每次就同一事项核对。主体或业务范围未得到肯定时，不对该主体下否定结论。
各项均用三态事实，否定只针对所问事项，不推导处罚或免责。
-/

namespace CnLaw.Semantics.SpecialEquipment.InspectionDuties
open CnLaw CnLaw.Organization

/-- 仅对已核实属于所查法定范围的对象评价。 -/
@[legal_model] def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 先单独核对两项法定条件，再由人员判断处理主体与证据冲突。 -/
@[legal_model] def entryConditions (assessed qualified : FactStatus) : FactStatus :=
  assessed.and qualified

@[legal_model] def qualification : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 51 "1"
        "特种设备检验、检测机构的检验、检测人员应当经考核，取得检验、检测人员资格，方可从事检验、检测工作。"
     methods := [.literal]
     conclusion := "考核和取得相应资格须在从业前具备。否认考核却确认依该考核取得资格，需复核证据。"
     scopeNote := "仅核检验、检测人员的个人条件，不推断机构核准。"
     externalFacts := ["人员身份、事前考核、依该考核取得相应资格。"] },
   fun staff assessed qualified =>
     withinScope staff (if assessed = .negated ∧ qualified = .established
       then .undetermined else entryConditions assessed qualified)⟩

theorem equipment_qualification_iff (s a q : FactStatus) :
    (qualification.expected s a q = .established ↔
      s = .established ∧ a = .established ∧ q = .established) ∧
    (qualification.expected s a q = .negated ↔ s = .established ∧
      (q = .negated ∨ (a = .negated ∧ q = .undetermined))) := by
  cases s <;> cases a <;> cases q <;> decide

theorem equipment_qualification_conflict (s : FactStatus) :
    entryConditions .negated .established = .negated ∧
    qualification.expected s .negated .established = .undetermined := by
  cases s <;> exact ⟨rfl, rfl⟩

@[legal_model] def practice : LegalModel
    (FactStatus → Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 51 "2"
        "特种设备检验、检测机构的检验、检测人员不得同时在两个以上检验、检测机构中执业；变更执业机构的，应当依法办理变更手续。"
     methods := [.literal]
     conclusion := "两个以上含两个。违反同时执业禁令和触发变更手续分别取决于同时执业机构数和有无变更。"
     scopeNote := "仅核人员的两项执业问题，先后任职不累加。不判断手续是否办妥。"
     externalFacts := ["人员身份、同一时点不同机构总数（缺数待核）、是否变更执业机构。"] },
   fun staff count changed =>
     (withinScope staff (match count with
        | none => .undetermined
        | some n => .ofBool (decide (2 ≤ n))),
      withinScope staff changed)⟩

theorem equipment_practice_count (n : Nat) (c : FactStatus) :
    practice.expected .established (some n) c =
      (if n ≤ 1 then .negated else .established, c) := by
  by_cases h : 2 ≤ n
  · have h' : ¬ n ≤ 1 := by omega
    simp [practice, withinScope, h, h', FactStatus.ofBool]
  · have h' : n ≤ 1 := by omega
    simp [practice, withinScope, h, h', FactStatus.ofBool]

theorem equipment_practice_threshold (c : FactStatus) :
    practice.expected .established (some 1) c = (.negated, c) ∧
    practice.expected .established (some 2) c = (.established, c) ∧
    practice.expected .established (some 3) c = (.established, c) ∧
    practice.expected .established none c = (.undetermined, c) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem equipment_practice_scope (s c : FactStatus) (n : Option Nat) (h : s ≠ .established) :
    practice.expected s n c = (.undetermined, .undetermined) := by
  simp [practice, withinScope, h]

@[legal_model] def workStandards : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 52 "1"
        "特种设备检验、检测工作应当遵守法律、行政法规的规定，并按照安全技术规范的要求进行。"
     methods := [.literal]
     conclusion := "法律、行政法规与安全技术规范并列，任一明确违反即不能认定三方面均合规。"
     scopeNote := "限本款工作要求，不核服务质量。"
     externalFacts := ["是否属于检验检测工作，是否分别遵守适用的法律、行政法规、安全技术规范。"] },
   fun work law regulation technical =>
     withinScope work ((law.and regulation).and technical)⟩

theorem equipment_work_standards (w l r t : FactStatus) :
    (workStandards.expected w l r t = .established ↔
      w = .established ∧ l = .established ∧ r = .established ∧ t = .established) ∧
    (workStandards.expected w l r t = .negated ↔
      w = .established ∧ (l = .negated ∨ r = .negated ∨ t = .negated)) := by
  cases w <;> cases l <;> cases r <;> cases t <;> decide

@[legal_model] def hazardResponse : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 53 "2"
        "特种设备检验、检测机构及其检验、检测人员在检验、检测中发现特种设备存在严重事故隐患时，应当及时告知相关单位，并立即向负责特种设备安全监督管理的部门报告。"
     methods := [.literal]
     conclusion := "发现严重事故隐患同时触发两项义务。分别检查未及时告知和未立即报告，履行一项不抵销另一项。"
     scopeNote := "依次输出共同触发、告知缺失、报告缺失。只查本款，未发现不推断设备安全。"
     externalFacts := ["检验检测机构或其人员身份、作业中发现严重事故隐患、及时告知相关单位、立即报告主管部门。"] },
   fun actor discovered notified reported =>
     let duty := withinScope actor discovered
     (duty, withinScope actor (discovered.and notified.not),
       withinScope actor (discovered.and reported.not))⟩

theorem equipment_hazard_trigger (a d n r : FactStatus) :
    (hazardResponse.expected a d n r).1 =
      (if a = .established then d else .undetermined) ∧
    (a ≠ .established → hazardResponse.expected a d n r =
      (.undetermined, .undetermined, .undetermined)) := by
  cases a <;> simp [hazardResponse, withinScope]

theorem equipment_hazard_omissions (d n r : FactStatus) :
    let gaps := (hazardResponse.expected .established d n r).2
    (gaps.1 = .established ↔ d = .established ∧ n = .negated) ∧
    (gaps.1 = .negated ↔ d = .negated ∨ n = .established) ∧
    (gaps.2 = .established ↔ d = .established ∧ r = .negated) ∧
    (gaps.2 = .negated ↔ d = .negated ∨ r = .established) := by
  cases d <;> cases n <;> cases r <;> decide

example : hazardResponse.expected .established .established .established .negated =
    (.established, .negated, .established) := by rfl

@[legal_model] def cooperation : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 54 "1"
        "特种设备生产、经营、使用单位应当按照安全技术规范的要求向特种设备检验、检测机构及其检验、检测人员提供特种设备相关资料和必要的检验、检测条件"
     methods := [.literal]
     conclusion := "按安全技术规范提供相关资料和必要条件是两项累积要求，仅完成其一不足。"
     scopeNote := "只核对向机构及人员提供的两项内容，资料真实性责任另核。"
     externalFacts := ["主体为特种设备生产、经营或使用单位，资料提供达标、必要检验检测条件提供达标。"] },
   fun unit materials conditions =>
     withinScope unit (materials.and conditions)⟩

theorem equipment_materials_and_conditions (u m c : FactStatus) :
    (cooperation.expected u m c = .established ↔
      u = .established ∧ m = .established ∧ c = .established) ∧
    (cooperation.expected u m c = .negated ↔
      u = .established ∧ (m = .negated ∨ c = .negated)) := by
  cases u <;> cases m <;> cases c <;> decide

@[legal_model] def confidentiality : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 55 "1"
        "特种设备检验、检测机构及其检验、检测人员对检验、检测过程中知悉的商业秘密，负有保密义务。"
     methods := [.literal]
     conclusion := "商业秘密属性与检验检测过程中知悉缺一不可。提供相关资料本身不能替代秘密属性认定。"
     scopeNote := "仅查本款保密义务触发，不评价其他保密依据或泄密事实。"
     externalFacts := ["机构或其人员身份、信息属商业秘密、在检验检测过程中知悉该信息。"] },
   fun actor secret learned =>
     withinScope actor (secret.and learned)⟩

theorem equipment_secrecy_scope (a s l : FactStatus) :
    (confidentiality.expected a s l = .established ↔
      a = .established ∧ s = .established ∧ l = .established) ∧
    (confidentiality.expected a s l = .negated ↔
      a = .established ∧ (s = .negated ∨ l = .negated)) := by
  cases a <;> cases s <;> cases l <;> decide

/-- 受检方已按要求配合，仍须另查所交资料的商业秘密属性。 -/
theorem equipment_materials_secrecy (s : FactStatus) :
    cooperation.expected .established .established .established = .established ∧
    confidentiality.expected .established s .established = s := by
  cases s <;> exact ⟨rfl, rfl⟩

@[legal_model] def complaint : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 56 "1"
        "特种设备检验机构及其检验人员利用检验工作故意刁难特种设备生产、经营、使用单位的，特种设备生产、经营、使用单位有权向负责特种设备安全监督管理的部门投诉，接到投诉的部门应当及时进行调查处理。"
     methods := [.literal]
     conclusion := "投诉权要求利用检验工作且故意刁难。主管部门接到此类投诉即须及时调查处理，不以先证实指控为条件。"
     scopeNote := "主体限检验机构或其检验人员与相应生产、经营、使用单位。仅检测业务不作本条判断。"
     externalFacts := ["双方主体及检验业务范围、利用检验工作、故意刁难该单位、主管部门收到该单位就此提出的投诉。"] },
   fun parties exploited deliberate received =>
     (withinScope parties (exploited.and deliberate), withinScope parties received)⟩

theorem equipment_complaint_right (p e d r : FactStatus) :
    let right := (complaint.expected p e d r).1
    (right = .established ↔ p = .established ∧ e = .established ∧ d = .established) ∧
    (right = .negated ↔ p = .established ∧ (e = .negated ∨ d = .negated)) := by
  cases p <;> cases e <;> cases d <;> cases r <;> decide

theorem equipment_complaint_receipt (p e d r : FactStatus) :
    let duty := (complaint.expected p e d r).2
    (duty = .established ↔ p = .established ∧ r = .established) ∧
    (duty = .negated ↔ p = .established ∧ r = .negated) := by
  cases p <;> cases r <;> simp [complaint, withinScope]

example : complaint.expected .established .established .undetermined .established =
    (.undetermined, .established) := by rfl

example : complaint.expected .established .established .established .negated =
    (.established, .negated) := by rfl

/-- 按条款顺序核对主引和全部辅引位置。 -/
example :
    [qualification.reading, practice.reading, workStandards.reading, hazardResponse.reading,
     cooperation.reading, confidentiality.reading, complaint.reading].map (fun r =>
       (r.source :: r.supporting.map (·.source)).map (fun s =>
         (s.provision.article, s.provision.paragraph))) =
    [[(51,"1")], [(51,"2")], [(52,"1")], [(53,"2")], [(54,"1")], [(55,"1")], [(56,"1")]] := by rfl

end CnLaw.Semantics.SpecialEquipment.InspectionDuties

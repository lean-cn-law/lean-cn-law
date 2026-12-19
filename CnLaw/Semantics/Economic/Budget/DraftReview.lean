import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国预算法》预算草案编制、报告与重点审查
2018-12-29 第二次修正并施行。第32、36、37、38、46、47、48条节选。
https://jdjc.mof.gov.cn/fgzd/202111/t20211111_3765227.htm

每问核同一年度、同一层级的对应事项。首参核主体、对象及记录一致性，
否定或未定均不作实体判断。其余事实分别取证，合取中确定缺项足以否定。
-/

namespace CnLaw.Semantics.Budget.DraftReview
open CnLaw CnLaw.Organization

@[legal_model] def inScope (scope answer : FactStatus) : FactStatus :=
  if scope = .established then answer else .undetermined

@[legal_model] def policyDraft :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 32 "2"
       "各级政府依据法定权限作出决定或者制定行政措施，凡涉及增加或者减少财政收入或者支出的，应当在预算批准前提出并在预算草案中作出相应安排。"
     methods := [.literal]
     conclusion := "收入或支出任一增减即触发。另查触发后是否欠缺批准前提出或草案安排。"
     scopeNote := "限各级政府依法定权限作出的决定或制定的行政措施。按批准时记录核查。"
     externalFacts := ["适用范围、收入有变、支出有变、批准前已提出、草案已相应安排。"] },
   fun scope revenue expense before arranged =>
     let trigger := revenue.or expense
     (inScope scope trigger, inScope scope (trigger.and (before.and arranged).not))⟩

theorem fiscal_change_trigger (r e b a : FactStatus) :
    (policyDraft.expected .established r e b a).1 =
      (if r = .established ∨ e = .established then .established
       else if r = .negated ∧ e = .negated then .negated else .undetermined) := by
  cases r <;> cases e <;> rfl

theorem fiscal_draft_omission (r e b a : FactStatus) :
    let gap := (policyDraft.expected .established r e b a).2
    (gap = .established ↔ (r = .established ∨ e = .established) ∧
      (b = .negated ∨ a = .negated)) ∧
    (gap = .negated ↔ (r = .negated ∧ e = .negated) ∨
      (b = .established ∧ a = .established)) := by
  cases r <;> cases e <;> cases b <;> cases a <;> decide

@[legal_model] def understatement :
    LegalModel (FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 36 "2"
       "各级政府、各部门、各单位应当依照本法规定，将所有政府收入全部列入预算，不得隐瞒、少列。"
     methods := [.literal]
     conclusion := "逐笔核少列，列入额低于应列额即成立。另核隐瞒事实。"
     scopeNote := "限各级政府、各部门、各单位的一笔政府收入。多列也不能据此确认全部合规。"
     externalFacts := ["适用范围、同口径应列额和实际列入额（非负整数分）。确认整笔未列按零，金额未核用缺值。"] },
   fun scope due listed =>
     inScope scope (match due, listed with
       | some d, some l => .ofBool (decide (l < d))
       | _, _ => .undetermined)⟩

theorem budget_understatement_test (d l : Nat) :
    understatement.expected .established (some d) (some l) =
      if d ≤ l then .negated else .established := by
  by_cases h : d ≤ l
  · simp [understatement, inScope, Nat.not_lt.mpr h, h, FactStatus.ofBool]
  · simp [understatement, inScope, Nat.lt_of_not_ge h, h, FactStatus.ofBool]

theorem budget_fen_neighbors (n : Nat) :
    let check := understatement.expected .established (some (n+1))
    check (some n) = .established ∧ check (some (n+1)) = .negated ∧
    check (some (n+2)) = .negated ∧
    understatement.expected .established (some 0) (some n) = .negated := by
  simp [budget_understatement_test]

theorem budget_amount_unknown (s : FactStatus) (x : Option Nat) :
    understatement.expected s none x = .undetermined ∧
    understatement.expected s x none = .undetermined := by
  cases s <;> cases x <;> exact ⟨rfl, rfl⟩

@[legal_model] def classification :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 37 "1"
       "各级预算支出应当依照本法规定，按其功能和经济性质分类编制。"
     methods := [.literal]
     conclusion := "功能分类和经济性质分类缺一不可。"
     scopeNote := "核各级预算支出的编制，报审细化程度另核。"
     externalFacts := ["适用范围、已按功能分类、已按经济性质分类。"] },
   fun scope functional economic =>
     inScope scope (functional.and economic)⟩

@[legal_model] def generalTransfer :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 38 "1"
       "一般性转移支付应当按照国务院规定的基本标准和计算方法编制。"
     methods := [.literal]
     conclusion := "一般性转移支付的基本标准与计算方法都应符合国务院规定。"
     scopeNote := "仅核一般性转移支付编制。"
     externalFacts := ["适用范围、标准符合、方法符合。"] },
   fun scope standard method =>
     inScope scope (standard.and method)⟩

@[legal_model] def specificTransfer :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 38 "1"
       "专项转移支付应当分地区、分项目编制。"
     methods := [.literal]
     conclusion := "专项转移支付同时按地区与项目编制。"
     scopeNote := "仅核专项转移支付编制。"
     externalFacts := ["适用范围、已分地区、已分项目。"] },
   fun scope region project =>
     inScope scope (region.and project)⟩

theorem budget_dual_classification (functional economic : FactStatus) :
    classification.expected .established functional economic =
      (if functional = .negated ∨ economic = .negated then .negated
       else if functional = .established ∧ economic = .established then .established
       else .undetermined) := by
  cases functional <;> cases economic <;> rfl

theorem transfer_standard_and_method (standard method : FactStatus) :
    generalTransfer.expected .established standard method =
      (if standard = .negated ∨ method = .negated then .negated
       else if standard = .established ∧ method = .established then .established
       else .undetermined) := by
  cases standard <;> cases method <;> rfl

theorem transfer_region_and_project (region project : FactStatus) :
    specificTransfer.expected .established region project =
      (if region = .negated ∨ project = .negated then .negated
       else if region = .established ∧ project = .established then .established
       else .undetermined) := by
  cases region <;> cases project <;> rfl

@[legal_model] def submissionDetail :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 46 "1"
       "本级一般公共预算支出，按其功能分类应当编列到项；按其经济性质分类，基本支出应当编列到款。"
     methods := [.literal]
     conclusion := "功能到项适用于全部本级一般公共预算支出，经济性质到款的明文要求限基本支出。"
     scopeNote := "限报人大审查批准的草案中一笔本级一般公共预算支出。核本句要求。"
     externalFacts := ["适用范围、功能已到项、属于基本支出、经济性质已到款。"] },
   fun scope item basic econSection =>
     inScope scope (item.and (basic.not.or econSection))⟩

theorem general_budget_detail_test (i b k : FactStatus) :
    let result := submissionDetail.expected .established i b k
    (result = .established ↔ i = .established ∧ (b = .negated ∨ k = .established)) ∧
    (result = .negated ↔ i = .negated ∨ (b = .established ∧ k = .negated)) := by
  cases i <;> cases b <;> cases k <;> decide

/-- 已按两维分类仍可能没有达到报审层级。 -/
theorem basic_expenditure_detail_gap (basic : FactStatus) :
    classification.expected .established .established .established = .established ∧
    submissionDetail.expected .established .established basic .negated = basic.not := by
  cases basic <;> exact ⟨rfl, rfl⟩

@[legal_model] def localReport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 47 "2"
       "地方各级政府在本级人民代表大会举行会议时，向大会作关于总预算草案和总预算执行情况的报告。"
     methods := [.literal]
     conclusion := "会期、总预算草案和总预算执行情况分别核实。"
     scopeNote := "核地方各级政府向本级人大作报告。"
     externalFacts := ["适用范围、报告在本级人大会议期间作出、涵盖总预算草案、涵盖总预算执行情况。"] },
   fun scope meeting draft execution =>
     inScope scope (meeting.and (draft.and execution))⟩

theorem local_budget_report_test (m d e : FactStatus) :
    let result := localReport.expected .established m d e
    (result = .established ↔ m = .established ∧ d = .established ∧ e = .established) ∧
    (result = .negated ↔ m = .negated ∨ d = .negated ∨ e = .negated) := by
  cases m <;> cases d <;> cases e <;> decide

@[legal_model] def priorityReview :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 48 "1.5"
       "（五）预算的编制是否完整，是否符合本法第四十六条的规定；"
     supporting := [⟨.inEdition ⟨"cn_05_019", "2018-12-29"⟩ 48 "1"
       "全国人民代表大会和地方各级人民代表大会对预算草案及其报告、预算执行情况的报告重点审查下列内容：",
       .relatedProvision, "确定审查主体、对象和审查强度。"⟩]
     methods := [.literal, .systematic]
     conclusion := "人大须重点审查编制完整性和第四十六条符合性。"
     scopeNote := "只问第五项两方面是否都已重点审查，不推定审查结论或批准。"
     externalFacts := ["适用范围、已重点审查完整性、已重点审查第四十六条全部要求。"] },
   fun scope completeness detail =>
     inScope scope (completeness.and detail)⟩

theorem budget_review_both_questions (completeness detail : FactStatus) :
    priorityReview.expected .established completeness detail =
      (if completeness = .negated ∨ detail = .negated then .negated
       else if completeness = .established ∧ detail = .established then .established
       else .undetermined) := by
  cases completeness <;> cases detail <;> rfl

/-- 一笔基本支出未到款，仍可完成两方面审查。 -/
theorem reviewed_despite_detail_failure (item : FactStatus) :
    submissionDetail.expected .established item .established .negated = .negated ∧
    priorityReview.expected .established .established .established = .established := by
  cases item <;> exact ⟨rfl, rfl⟩

theorem budget_unverified_scope (s a b c d : FactStatus) (x y : Option Nat)
    (h : s ≠ .established) :
    policyDraft.expected s a b c d = (.undetermined, .undetermined) ∧
    understatement.expected s x y = .undetermined ∧
    classification.expected s a b = .undetermined ∧
    generalTransfer.expected s a b = .undetermined ∧
    specificTransfer.expected s a b = .undetermined ∧
    submissionDetail.expected s a b c = .undetermined ∧
    localReport.expected s a b c = .undetermined ∧
    priorityReview.expected s a b = .undetermined := by
  simp [policyDraft, understatement, classification, generalTransfer, specificTransfer,
    submissionDetail, localReport, priorityReview, inScope, h]

example : policyDraft.expected .established .undetermined .established .negated .established =
    (.established, .established) := rfl

example : [policyDraft.reading,
    understatement.reading,
    classification.reading,
    generalTransfer.reading,
    specificTransfer.reading,
    submissionDetail.reading,
    localReport.reading,
    priorityReview.reading].flatMap (fun r =>
      (r.source :: r.supporting.map (·.source)).map fun q =>
        (q.provision.article, q.provision.paragraph)) =
    [(32,"2"), (36,"2"), (37,"1"), (38,"1"), (38,"1"), (46,"1"), (47,"2"),
     (48,"1.5"), (48,"1")] := rfl

end CnLaw.Semantics.Budget.DraftReview

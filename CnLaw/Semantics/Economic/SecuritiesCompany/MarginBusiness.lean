import CnLaw.Semantics.CivilCommercial.SecuritiesCompany.BusinessControls

/-!
# 《中华人民共和国证券法》证券公司融资融券的准入与利益冲突防范
2019年修订，2020-03-01施行。第122条核准事项与第128条第1款利益冲突防范。
名义展业、申请时限、持证、准入与关联融资（第118、119、120、123条）沿用 BusinessControls。
同一次判断只用同一主体、时点和事项的证据。事实冲突未解时该事实填未定。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html
-/

namespace CnLaw.Semantics.SecuritiesCompany.MarginBusiness
open CnLaw CnLaw.Organization

open CnLaw.Semantics.SecuritiesCompany.BusinessControls

/-- 每一类事项各自核准，不用一项的核准填补另一项。 -/
@[legal_model, legal_non_action] inductive Matter where
  | businessScope | majorHolder | controller | merger | division | suspension | dissolution | bankruptcy
  deriving DecidableEq

@[legal_model] def matters : LegalModel (List Matter) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 122 "1"
        "证券公司变更证券业务范围，变更主要股东或者公司的实际控制人，合并、分立、停业、解散、破产，应当经国务院证券监督管理机构核准。"
     methods := [.literal]
     conclusion := "第二个变更分别支配主要股东和实际控制人，各类事项均可独立触发核准要求。"
     scopeNote := "限本条列明的核准事由。" },
   [.businessScope, .majorHolder, .controller, .merger, .division, .suspension, .dissolution, .bankruptcy]⟩

@[legal_model] def matterTerms : LegalModel.EnumerationMapping matters where
  entries := [("变更证券业务范围", [.businessScope]), ("变更主要股东", [.majorHolder]),
    ("公司的实际控制人", [.controller]), ("合并", [.merger]), ("分立", [.division]),
    ("停业", [.suspension]), ("解散", [.dissolution]), ("破产", [.bankruptcy])]

/-- 对每一事项分别输出须核准、须核准而尚未获核准。 -/
@[legal_model] def changeReview :
    LegalModel (FactStatus → Matter → (Matter → FactStatus) → (Matter → FactStatus) →
      FactStatus × FactStatus) :=
  ⟨{ source := matters.reading.source
     methods := [.literal]
     conclusion := "取得该项核准只消除相应欠缺，核准要求仍然存在。"
     scopeNote := "不推断核准文书份数或其他法上的效力。"
     externalFacts := ["证券公司身份、逐项发生情况及监管机构对该事项的核准。"] },
   fun firm m occurs approved =>
     let need := (FactStatus.ofBool (matters.expected.contains m)).and (occurs m)
     (forFirm firm need, forFirm firm (need.and (approved m).not))⟩

theorem firm_change_review (f : FactStatus) (m : Matter) (c a : Matter → FactStatus) :
    (changeReview.expected f m c a).1 = (if f = .established then c m else .undetermined) ∧
    ((changeReview.expected f m c a).2 = .established ↔
      f = .established ∧ c m = .established ∧ a m = .negated) ∧
    ((changeReview.expected f m c a).2 = .negated ↔
      f = .established ∧ (c m = .negated ∨ a m = .established)) := by
  have h : matters.expected.contains m = true := by cases m <;> decide
  simp only [changeReview]
  rw [h]
  simp only [FactStatus.ofBool, FactStatus.established_and]
  cases f <;> cases c m <;> cases a m <;> decide

/-- 同一核准事实同时针对增办本项及对应的业务范围变更。 -/
theorem margin_expansion_gap (c a : Matter → FactStatus) (h : c .businessScope = .established) :
    (changeReview.expected .established .businessScope c a).2 =
      (marginEntry.expected .established (a .businessScope) .established).not := by
  simp only [changeReview, h]
  cases a .businessScope <;> rfl

/-- 增办融资融券确属范围变更且共用核准事实时，逐项核准要求和准入分别核对。
即使其他七项全部获准，也不能代替本项。持证未明与未持证须区分。 -/
theorem margin_expansion_access (c a : Matter → FactStatus) (l : FactStatus)
    (h : c .businessScope = .established) :
    (changeReview.expected .established .businessScope c a).1 = .established ∧
    marginEntry.expected .established (a .businessScope) l =
      (if a .businessScope = .negated ∨ l = .negated then .negated
       else if a .businessScope = .established ∧ l = .established then .established
       else .undetermined) := by
  constructor
  · simpa only [ite_true, h] using
      (firm_change_review .established .businessScope c a).1
  · simpa using securities_margin_entry_cases .established (a .businessScope) l

-- 已获设立批准、末日申请且变更获准，实际经营时仍无证。
example :
    nameBan.expected .established .established .established = .negated ∧
    filingTime.expected .established (some 15) = .established ∧
    unlicensed.expected .established .negated .established = .established ∧
    marginEntry.expected .established .established .negated = .negated :=
  ⟨rfl, securities_timely_but_unlicensed .established⟩

-- 持证且其余七项均获准，范围变更核准未明，准入仍待核。
example :
    let a : Matter → FactStatus := fun k => if k = .businessScope then .undetermined else .established
    changeReview.expected .established .businessScope (fun _ => .established) a =
      (.established, .undetermined) ∧
    marginEntry.expected .established (a .businessScope) .established = .undetermined := by
  exact ⟨rfl, rfl⟩

-- 准入成立，股东也是客户。依规融资融券的例外不及另行担保。
example :
    marginEntry.expected .established .established .established = .established ∧
    relatedRestrictions.expected .established
      (fun r => if r = .shareholder then .established else .negated)
      .established .established .established = (.negated, .established) := by
  exact ⟨rfl, rfl⟩

/-- 两类利益冲突的防范对象。 -/
@[legal_model, legal_non_action] inductive Conflict where
  | firmClient | betweenClients
  deriving DecidableEq

@[legal_model] def conflicts : LegalModel (List Conflict) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 128 "1"
        "防范公司与客户之间、不同客户之间的利益冲突。"
     methods := [.literal]
     conclusion := "防范对象同时包括公司与客户、不同客户之间的利益冲突。"
     scopeNote := "不以已发生实际损失为前提。" },
   [.firmClient, .betweenClients]⟩

@[legal_model] def conflictTerms : LegalModel.EnumerationMapping conflicts where
  entries := [("公司与客户之间", [.firmClient]), ("不同客户之间", [.betweenClients])]

/-- 核内控制度与有效隔离措施是否共同覆盖两类冲突。 -/
@[legal_model] def controls :
    LegalModel (FactStatus → FactStatus → (Conflict → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 128 "1"
        "证券公司应当建立健全内部控制制度，采取有效隔离措施，防范公司与客户之间、不同客户之间的利益冲突。"
     methods := [.literal]
     conclusion := "制度健全和有效隔离须兼备，隔离的防范范围须覆盖两类冲突。"
     scopeNote := "不要求两套独立措施，也不据此判定实际没有冲突。"
     externalFacts := ["证券公司身份、内控制度是否健全、已采取的隔离措施对各类风险是否有效。"] },
   fun firm system effective =>
     forFirm firm (system.and (FactStatus.all (conflicts.expected.map effective)))⟩

theorem firm_conflict_controls (f s : FactStatus) (e : Conflict → FactStatus) :
    (controls.expected f s e = .established ↔ f = .established ∧ s = .established ∧
      e .firmClient = .established ∧ e .betweenClients = .established) ∧
    (controls.expected f s e = .negated ↔ f = .established ∧
      (s = .negated ∨ e .firmClient = .negated ∨ e .betweenClients = .negated)) := by
  simp only [controls, conflicts, List.map, FactStatus.all]
  cases f <;> cases s <;> cases e .firmClient <;> cases e .betweenClients <;> decide

example : marginEntry.expected .established .established .established = .established ∧
    controls.expected .established .established
      (fun k => if k = .firmClient then .established else .negated) = .negated := by
  decide

/-- 制度健全且公司与客户之间的隔离有效，另一类效果未知时仍待核。 -/
theorem margin_controls_pending (e : Conflict → FactStatus)
    (h : e .firmClient = .established) (k : e .betweenClients = .undetermined) :
    controls.expected .established .established e = .undetermined := by
  simp only [controls, conflicts, List.map, h, k]
  rfl

-- 固定本专题保留的四处引文位置。
example :
    [matters.reading, changeReview.reading, conflicts.reading, controls.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(122, "1"), (122, "1"), (128, "1"), (128, "1")] := by rfl

end CnLaw.Semantics.SecuritiesCompany.MarginBusiness

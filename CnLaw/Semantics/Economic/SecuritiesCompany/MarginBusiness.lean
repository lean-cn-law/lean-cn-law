import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》证券公司融资融券的准入与利益冲突防范
2019年修订，2020-03-01施行。第118、119、120、122、123、128条的选定规则。
先查名义展业、申请时限与持证，再查具体业务和变更核准，最后查关联融资与隔离。
同一次判断只用同一主体、时点和事项的证据。事实冲突未解时该事实填未定。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html
-/

namespace CnLaw.Semantics.SecuritiesCompany.MarginBusiness
open CnLaw CnLaw.Organization

/-- 任何单位或个人，核对实际行为是否落入名义展业禁令。 -/
@[legal_model] def nameBan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 118 "2"
        "未经国务院证券监督管理机构批准，任何单位和个人不得以证券公司名义开展证券业务活动。"
     methods := [.literal]
     conclusion := "未经批准和实际以证券公司名义开展证券业务须同时成立。"
     scopeNote := "不判断设立条件是否齐备，也不由批准推定持证。"
     externalFacts := ["监管机构的设立批准、以证券公司名义开展证券业务的事实。"] },
   fun approval activity => approval.not.and activity⟩

theorem firm_name_ban_bounds (a b : FactStatus) :
    (nameBan.expected a b = .established ↔ a = .negated ∧ b = .established) ∧
    (nameBan.expected a b = .negated ↔ a = .established ∨ b = .negated) := by
  cases a <;> cases b <;> decide

/-- 证券公司专用判断。主体不符或未明时不作本条下的肯否结论。 -/
@[legal_model] def forFirm (firm result : FactStatus) : FactStatus :=
  if firm = .established then result else .undetermined

/-- 已向指定机关申请的场合，核从领取营业执照起依法计入的日数。
未申请或计日未核均不能判定已提交申请的及时性。另核无证经营禁令。 -/
@[legal_model] def permitCheck :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 119 "3"
        "证券公司应当自领取营业执照之日起十五日内，向国务院证券监督管理机构申请经营证券业务许可证。未取得经营证券业务许可证，证券公司不得经营证券业务。"
     methods := [.literal]
     conclusion := "十五日内含第十五日。申请期限约束申请行为，禁令取决于是否取得许可证。"
     scopeNote := "不计算日历或推断尚未申请者是否逾期。"
     externalFacts := ["证券公司身份、实际申请的法定计入日数（含起算和顺延处理）、经营证券业务许可证取得情况。"] },
   fun firm days licensed =>
     (forFirm firm (match days with
       | none => .undetermined
       | some n => FactStatus.ofBool (decide (n ≤ 15))),
      forFirm firm licensed.not)⟩

theorem permit_filing_window (n : Nat) (l : FactStatus) :
    ((permitCheck.expected .established (some n) l).1 = .established ↔ n < 16) ∧
    ((permitCheck.expected .established (some n) l).1 = .negated ↔ 15 < n) := by
  by_cases h : n ≤ 15 <;> simp [permitCheck, forFirm, h, FactStatus.ofBool] <;> omega

theorem permit_filing_neighbors (l : FactStatus) :
    (permitCheck.expected .established (some 0) l).1 = .established ∧
    (permitCheck.expected .established (some 14) l).1 = .established ∧
    (permitCheck.expected .established (some 15) l).1 = .established ∧
    (permitCheck.expected .established (some 16) l).1 = .negated := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem permit_missing_days (l : FactStatus) :
    permitCheck.expected .established none l = (.undetermined, l.not) := rfl

theorem permit_wrong_subject (f l : FactStatus) (d : Option Nat) (h : f ≠ .established) :
    permitCheck.expected f d l = (.undetermined, .undetermined) := by
  simp [permitCheck, forFirm, h]

/-- 只查融资融券这一项。核准事实必须涵盖本项，不能用其他业务核准代替。 -/
@[legal_model] def marginEntry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1"
        "经国务院证券监督管理机构核准，取得经营证券业务许可证，证券公司可以经营下列部分或者全部证券业务："
     supporting := [
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.5" "（五）证券融资融券；",
        .relatedProvision, "只核第五项业务的准入。"⟩,
       ⟨permitCheck.reading.source, .relatedProvision, "同一经营许可证，未取得时不得经营。"⟩]
     methods := [.literal]
     conclusion := "部分核准不当然涵盖融资融券。须本项已核准且已取得许可证。"
     scopeNote := "仅查第一款的许可条件，不判断某笔交易合规。"
     externalFacts := ["证券公司身份、经营许可证、监管机构对本项业务的核准。"] },
   fun firm licensed authorized => forFirm firm (licensed.and authorized)⟩

theorem margin_entry_bounds (f l a : FactStatus) :
    (marginEntry.expected f l a = .established ↔
      f = .established ∧ l = .established ∧ a = .established) ∧
    (marginEntry.expected f l a = .negated ↔
      f = .established ∧ (l = .negated ∨ a = .negated)) := by
  cases f <;> cases l <;> cases a <;> decide

/-- 即使按时申请且设立获批，未取得许可证仍受禁令约束。 -/
theorem timely_filing_no_margin (d : Option Nat) (a : FactStatus) :
    nameBan.expected .established .established = .negated ∧
    (permitCheck.expected .established d .negated).2 = .established ∧
    marginEntry.expected .established .negated a = .negated := by
  exact ⟨rfl, rfl, rfl⟩

theorem margin_permit_independence (d : Option Nat) (l : FactStatus) :
    (permitCheck.expected .established d l).2 = l.not ∧
    marginEntry.expected .established l .established = l ∧
    marginEntry.expected .established l .negated = .negated := by
  cases l <;> exact ⟨rfl, rfl, rfl⟩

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
  simp only [changeReview, h, FactStatus.ofBool, FactStatus.established_and]
  cases f <;> cases c m <;> cases a m <;> decide

/-- 同一核准事实同时针对增办本项及对应的业务范围变更。 -/
theorem margin_expansion_gap (c a : Matter → FactStatus) (h : c .businessScope = .established) :
    (changeReview.expected .established .businessScope c a).2 =
      (marginEntry.expected .established .established (a .businessScope)).not := by
  simp only [changeReview, h]
  cases a .businessScope <;> rfl

/-- 按同一受益人与本公司的关系分别查明，两种身份允许重合。 -/
@[legal_model, legal_non_action] inductive Link where
  | shareholder | affiliate
  deriving DecidableEq

@[legal_model] def links : LegalModel (List Link) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 123 "2"
        "不得为其股东或者股东的关联人提供融资或者担保。"
     methods := [.literal]
     conclusion := "股东及该股东的关联人分别列入受益人范围。"
     scopeNote := "不定义关联关系的认定标准。" },
   [.shareholder, .affiliate]⟩

@[legal_model] def linkTerms : LegalModel.EnumerationMapping links where
  entries := [("其股东", [.shareholder]), ("股东的关联人", [.affiliate])]

/-- 对所查的一笔融资或担保，分别返回对象命中与适用例外后的禁止状态。
margin 表示该笔给付属于融资融券，符合规定与否另查。 -/
@[legal_model] def relatedBan :
    LegalModel (FactStatus → (Link → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 123 "2"
        "证券公司除依照规定为其客户提供融资融券外，不得为其股东或者股东的关联人提供融资或者担保。"
     methods := [.literal]
     conclusion := "对象有任一关联即进入检查。仅客户身份不足，还须本笔属于融资融券并依照规定。"
     scopeNote := "第一项仅为对象关系，第二项才判断禁令。不据例外推定有权经营。"
     externalFacts := ["证券公司身份、受益人关系、客户身份、本笔业务性质和依规情况。"] },
   fun firm rel client margin compliant =>
     let covered := links.expected.foldr (fun k acc => (rel k).or acc) .negated
     let exception := client.and (margin.and compliant)
     (covered, forFirm firm (covered.and exception.not))⟩

theorem related_funding_target (f x y z : FactStatus) (r : Link → FactStatus) :
    ((relatedBan.expected f r x y z).1 = .established ↔
      r .shareholder = .established ∨ r .affiliate = .established) ∧
    ((relatedBan.expected f r x y z).1 = .negated ↔
      r .shareholder = .negated ∧ r .affiliate = .negated) := by
  simp only [relatedBan, links, List.foldr]
  cases r .shareholder <;> cases r .affiliate <;> decide

theorem related_funding_exception (f x y z : FactStatus) (r : Link → FactStatus) :
    let target := (relatedBan.expected f r x y z).1
    ((relatedBan.expected f r x y z).2 = .established ↔ f = .established ∧
      target = .established ∧ (x = .negated ∨ y = .negated ∨ z = .negated)) ∧
    ((relatedBan.expected f r x y z).2 = .negated ↔ f = .established ∧
      (target = .negated ∨ (x = .established ∧ y = .established ∧ z = .established))) := by
  simp only [relatedBan]
  generalize links.expected.foldr (fun k acc => (r k).or acc) .negated = t
  cases f <;> cases t <;> cases x <;> cases y <;> cases z <;> decide

theorem related_margin_pending (r : Link → FactStatus) (h : r .affiliate = .established) :
    (relatedBan.expected .established r .established .established .undetermined).2 =
      .undetermined ∧
    (relatedBan.expected .established r .established .negated .undetermined).2 =
      .established := by
  simp only [relatedBan, links, List.foldr, h]
  cases r .shareholder <;> exact ⟨rfl, rfl⟩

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

-- 逐个固定主引及辅引的位置，避免改号后计算仍然通过。
example :
    let pos := fun (s : LawSource.SourceText) => (s.provision.article, s.provision.paragraph)
    [nameBan.reading, permitCheck.reading, marginEntry.reading, matters.reading,
      changeReview.reading, links.reading, relatedBan.reading, conflicts.reading,
      controls.reading].map (fun r => (pos r.source, r.supporting.map (fun s => pos s.source))) =
    [((118, "2"), []), ((119, "3"), []), ((120, "1"), [(120, "1.5"), (119, "3")]),
     ((122, "1"), []), ((122, "1"), []), ((123, "2"), []), ((123, "2"), []),
     ((128, "1"), []), ((128, "1"), [])] := by rfl

end CnLaw.Semantics.SecuritiesCompany.MarginBusiness

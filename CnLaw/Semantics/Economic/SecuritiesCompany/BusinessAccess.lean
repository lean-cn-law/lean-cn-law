import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》证券公司经营准入与业务变更
2019-12-28 修订公布，2020-03-01 施行。第118至123条所选款句。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212252/content.html

先区分名义、申请期限和业务许可，再按法定项号核注册资本，最后查变更与关联融资。
逐项输出局部条件。主体不符或未核实时不对其作公司专属判断，证据冲突记未定。
-/

namespace CnLaw.Semantics.SecuritiesCompany.BusinessAccess
open CnLaw CnLaw.Organization

/-- 任何单位和个人。依次输入设立批准、使用证券公司名义、开展证券业务活动。 -/
@[legal_model] def nameBan : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 118 "2"
       "未经国务院证券监督管理机构批准，任何单位和个人不得以证券公司名义开展证券业务活动。"
     methods := [.literal]
     conclusion := "未经批准与以该名义开展证券业务须同时具备才命中本款禁令。"
     scopeNote := "仅核名义使用，不判断设立申请是否应获批准。"
     externalFacts := ["同一主体、同一时点的批准、名义及业务活动。"] },
   fun approval name activity => approval.not.and (name.and activity)⟩

theorem broker_name_elements (a n b : FactStatus) :
    (nameBan.expected a n b = .established ↔
      a = .negated ∧ n = .established ∧ b = .established) ∧
    (nameBan.expected a n b = .negated ↔
      a = .established ∨ n = .negated ∨ b = .negated) := by
  cases a <;> cases n <;> cases b <;> decide

/-- 自领取营业执照至向法定机关申请经营许可的依法计入日数。另查无证禁业。 -/
@[legal_model] def licenceCheck :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 119 "3"
       "证券公司应当自领取营业执照之日起十五日内，向国务院证券监督管理机构申请经营证券业务许可证。未取得经营证券业务许可证，证券公司不得经营证券业务。"
     methods := [.literal]
     conclusion := "十五日内含第十五日。申请及时与取得许可证分别核实。"
     scopeNote := "第一项仅核已申请的及时性，第二项核禁令，不推断已经经营。"
     externalFacts := ["证券公司身份、依法计入日数（起算、顺延或申请未核时缺值）、持证状态。"] },
   fun company elapsed licensed =>
     if company = .established then
       (match elapsed with
        | none => .undetermined
        | some d => .ofBool (decide (d ≤ 15)), licensed.not)
     else (.undetermined, .undetermined)⟩

theorem broker_filing_days (d : Nat) (l : FactStatus) :
    licenceCheck.expected .established (some d) l =
      (if d < 16 then .established else .negated, l.not) := by
  change (FactStatus.ofBool (decide (d ≤ 15)), l.not) = _
  by_cases h : d ≤ 15
  · simp [h, show d < 16 by omega, FactStatus.ofBool]
  · simp [h, show ¬ d < 16 by omega, FactStatus.ofBool]

theorem broker_filing_missing (l : FactStatus) :
    licenceCheck.expected .established none l = (.undetermined, l.not) := rfl

example : [14, 15, 16].map (fun d => licenceCheck.expected .established (some d) .negated) =
    [(.established, .established), (.established, .established), (.negated, .established)] := by rfl

/-- 按第120条第1款印刷项号划分的业务类别。第八项须另核业务归类。 -/
@[legal_model, legal_non_action] inductive Business where
  | brokerage | advice | financialAdvisory | underwritingAndSponsorship
  | margin | marketMaking | proprietary | other
  deriving DecidableEq

@[legal_model] def categories : LegalModel (List Business) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1"
       "经国务院证券监督管理机构核准，取得经营证券业务许可证，证券公司可以经营下列部分或者全部证券业务："
     supporting := [
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.1" "（一）证券经纪；",
         .relatedProvision, "第1项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.2" "（二）证券投资咨询；",
         .relatedProvision, "第2项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.3" "（三）与证券交易、证券投资活动有关的财务顾问；",
         .relatedProvision, "第3项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.4" "（四）证券承销与保荐；",
         .relatedProvision, "第4项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.5" "（五）证券融资融券；",
         .relatedProvision, "第5项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.6" "（六）证券做市交易；",
         .relatedProvision, "第6项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.7" "（七）证券自营；",
         .relatedProvision, "第7项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.8" "（八）其他证券业务。",
         .relatedProvision, "第8项业务类别。"⟩]
     methods := [.literal]
     conclusion := "部分或全部允许按项核对，承销与保荐同属第四项。"
     scopeNote := "第八项保留其他证券业务，不据此自动纳入新产品。" },
   [.brokerage, .advice, .financialAdvisory, .underwritingAndSponsorship,
    .margin, .marketMaking, .proprietary, .other]⟩

@[legal_model] def categoryTerms : LegalModel.EnumerationMapping categories :=
  { entries := [("证券经纪", [.brokerage]), ("证券投资咨询", [.advice]),
      ("与证券交易、证券投资活动有关的财务顾问", [.financialAdvisory]),
      ("证券承销与保荐", [.underwritingAndSponsorship]), ("证券融资融券", [.margin]),
      ("证券做市交易", [.marketMaking]), ("证券自营", [.proprietary]), ("其他证券业务", [.other])] }

/-- 核准限所查业务，持证沿用第119条的同一事实。 -/
@[legal_model] def businessAccess :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ categories.reading with
     conclusion := "所查业务获核准且已取得经营证券业务许可证，才具备本款许可条件。"
     scopeNote := "限已归入本款的单项业务，其他监管要求另核。"
     externalFacts := ["证券公司身份、该业务核准、取得经营证券业务许可证。"] },
   fun company cleared licensed =>
     if company = .established then cleared.and licensed else .undetermined⟩

theorem broker_access_elements (c a l : FactStatus) :
    (businessAccess.expected c a l = .established ↔
      c = .established ∧ a = .established ∧ l = .established) ∧
    (businessAccess.expected c a l = .negated ↔
      c = .established ∧ (a = .negated ∨ l = .negated)) := by
  cases c <;> cases a <;> cases l <;> decide

theorem broker_licence_independent (d : Option Nat) (a : FactStatus) :
    (licenceCheck.expected .established d .negated).2 = .established ∧
    businessAccess.expected .established a .negated = .negated := by
  cases a <;> exact ⟨rfl, rfl⟩

/-- 完整业务清单按项号去重。缺清单或空清单均不能选档。单位为分。 -/
@[legal_model] def capitalFloor : LegalModel (Option (List Business) → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 121 "1"
       "证券公司经营本法第一百二十条第一款第（一）项至第（三）项业务的，注册资本最低限额为人民币五千万元；经营第（四）项至第（八）项业务之一的，注册资本最低限额为人民币一亿元；经营第（四）项至第（八）项业务中两项以上的，注册资本最低限额为人民币五亿元。"
     supporting := [⟨categories.reading.source, .relatedProvision, "按第120条第一款的业务项号计数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "两项以上含两项。混合经营须同时满足适用下限，取较高值，不加总。"
     scopeNote := "仅计算证券公司的法定基准，不判实缴或调整后的实际要求。"
     externalFacts := ["证券公司的完整业务归类，按法定项号输入。"] },
   fun portfolio => match portfolio with
    | none | some [] => none
    | some xs =>
      let count := ((categories.expected.drop 3).filter (fun b => xs.contains b)).length
      some (if count ≥ 2 then 50000000000 else if count = 1 then 10000000000 else 5000000000)⟩

theorem broker_floor_missing (xs : Option (List Business)) :
    capitalFloor.expected xs = none ↔ xs = none ∨ xs = some [] := by
  cases xs with
  | none => decide
  | some l => cases l <;> simp [capitalFloor]

theorem broker_portfolio_tiers (b : Business) (xs : List Business) :
    let n := [Business.underwritingAndSponsorship, .margin, .marketMaking, .proprietary, .other].filter
      (fun k => (b :: xs).contains k)
    capitalFloor.expected (some (b :: xs)) =
      some (if n.length = 0 then 5000000000 else if n.length = 1 then 10000000000 else 50000000000) := by
  let n := ((categories.expected.drop 3).filter (fun k => (b :: xs).contains k)).length
  change some (if n ≥ 2 then 50000000000 else if n = 1 then 10000000000 else 5000000000) =
    some (if n = 0 then 5000000000 else if n = 1 then 10000000000 else 50000000000)
  (repeat' split) <;> first | rfl | omega

theorem broker_duplicate_item (b : Business) (xs : List Business) :
    capitalFloor.expected (some (b :: b :: xs)) = capitalFloor.expected (some (b :: xs)) := by
  simp [capitalFloor]

example : capitalFloor.expected (some [.brokerage, .advice]) = some 5000000000 ∧
    capitalFloor.expected (some [.brokerage, .margin, .margin]) = some 10000000000 ∧
    capitalFloor.expected (some [.margin, .other]) = some 50000000000 := by decide

/-- 只核监管机构拟调整的限额是否守住第一款底线，金额为分。 -/
@[legal_model] def adjustment :
    LegalModel (Option (List Business) → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 121 "2"
       "国务院证券监督管理机构根据审慎监管原则和各项业务的风险程度，可以调整注册资本最低限额，但不得少于前款规定的限额。"
     supporting := [⟨capitalFloor.reading.source, .relatedProvision, "调整不得突破第一款相应下限。"⟩]
     methods := [.literal]
     conclusion := "不得少于允许相等，未核定金额或适用档位时保留未定。"
     scopeNote := "仅核数额，不能推出有权调整、符合审慎要求或已作调整。"
     externalFacts := ["对应业务范围及拟定限额。"] },
   fun xs amount => match capitalFloor.expected xs, amount with
    | some floor, some value => .ofBool (decide (floor ≤ value))
    | _, _ => .undetermined⟩

theorem broker_adjustment_pending (xs : Option (List Business)) (a : Option Nat) :
    adjustment.expected xs a = .undetermined ↔ xs = none ∨ xs = some [] ∨ a = none := by
  change (match capitalFloor.expected xs, a with
    | some f, some v => FactStatus.ofBool (decide (f ≤ v))
    | _, _ => .undetermined) = _ ↔ _
  rw [← or_assoc, ← broker_floor_missing]
  cases capitalFloor.expected xs <;> cases a <;> simp [FactStatus.ofBool] <;> split <;> decide

theorem broker_adjustment_limit (xs : Option (List Business)) (f v : Nat)
    (h : capitalFloor.expected xs = some f) :
    adjustment.expected xs (some v) = (if v < f then .negated else .established) := by
  by_cases hv : v < f
  · simp [adjustment, h, hv, Nat.not_le.mpr hv, FactStatus.ofBool]
  · simp [adjustment, h, hv, Nat.le_of_not_gt hv, FactStatus.ofBool]

theorem broker_adjustment_cent (xs : Option (List Business)) (f : Nat)
    (h : capitalFloor.expected xs = some f) :
    adjustment.expected xs (some (f - 1)) = .negated ∧
    adjustment.expected xs (some f) = .established ∧
    adjustment.expected xs (some (f + 1)) = .established := by
  have pos : 0 < f := by
    simp only [capitalFloor] at h
    (repeat' split at h) <;> simp_all <;> omega
  simp [broker_adjustment_limit xs f _ h, show f - 1 < f by omega]

/-- 第122条前两处分句所列变更对象。 -/
@[legal_model, legal_non_action] inductive SubjectMatter where
  | businessScope | majorShareholder | controller
  deriving DecidableEq

@[legal_model] def matters : LegalModel (List SubjectMatter) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 122 "1"
       "证券公司变更证券业务范围，变更主要股东或者公司的实际控制人"
     methods := [.literal]
     conclusion := "三个对象中任一发生变更即进入变更核准路径。"
     scopeNote := "不含合并、分立、停业、解散、破产等另列事项。" },
   [.businessScope, .majorShareholder, .controller]⟩

@[legal_model] def matterTerms : LegalModel.EnumerationMapping matters :=
  { entries := [("证券业务范围", [.businessScope]), ("主要股东", [.majorShareholder]),
      ("公司的实际控制人", [.controller])] }

/-- 逐案判断核准要求与该变更尚缺核准。 -/
@[legal_model] def changeReview :
    LegalModel (FactStatus → (SubjectMatter → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 122 "1"
       "应当经国务院证券监督管理机构核准。"
     supporting := [⟨matters.reading.source, .relatedProvision, "同条列举的三类变更对象。"⟩]
     methods := [.literal]
     conclusion := "变更触发核准要求，取得核准只消除本次缺项。"
     scopeNote := "一项变更一次核对，不以原经营许可替代新核准。"
     externalFacts := ["公司身份、各对象是否变更、该变更是否获核准。"] },
   fun company changed approved =>
     if company = .established then
       let duty := (changed .businessScope).or ((changed .majorShareholder).or (changed .controller))
       (duty, duty.and approved.not)
     else (.undetermined, .undetermined)⟩

theorem broker_change_trigger (f : SubjectMatter → FactStatus) (a : FactStatus) :
    ((changeReview.expected .established f a).1 = .established ↔
      ∃ m, f m = .established) ∧
    ((changeReview.expected .established f a).1 = .negated ↔
      ∀ m, f m = .negated) := by
  have ex : (∃ m, f m = .established) ↔ f .businessScope = .established ∨
      f .majorShareholder = .established ∨ f .controller = .established := by
    constructor
    · rintro ⟨m,h⟩
      cases m <;> simp [h]
    · rintro (h|h|h)
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
  have all : (∀ m, f m = .negated) ↔ f .businessScope = .negated ∧
      f .majorShareholder = .negated ∧ f .controller = .negated := by
    exact ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨x,y,z⟩ m => by cases m <;> assumption⟩
  rw [ex, all]
  simp only [changeReview, ite_true]
  cases f .businessScope <;> cases f .majorShareholder <;> cases f .controller <;> decide

theorem broker_change_outstanding (f : SubjectMatter → FactStatus) (a : FactStatus) :
    (changeReview.expected .established f a).2 =
      (if a = .established then .negated else
       if a = .negated then (changeReview.expected .established f a).1 else
       if (changeReview.expected .established f a).1 = .negated then .negated else .undetermined) := by
  simp only [changeReview, ite_true]
  cases (f .businessScope).or ((f .majorShareholder).or (f .controller)) <;> cases a <;> decide

/-- 第123条第2款的受益人关系，两者可同时成立。 -/
@[legal_model, legal_non_action] inductive Tie where
  | shareholder | shareholderAffiliate
  deriving DecidableEq

@[legal_model] def ties : LegalModel (List Tie) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 123 "2"
       "其股东或者股东的关联人"
     methods := [.literal]
     conclusion := "两类关系任一成立即可，不要求两者兼具。"
     scopeNote := "关联关系指向股东。" },
   [.shareholder, .shareholderAffiliate]⟩

@[legal_model] def tieTerms : LegalModel.EnumerationMapping ties :=
  { entries := [("其股东", [.shareholder]), ("股东的关联人", [.shareholderAffiliate])] }

/-- 同一受益人，分别问拟提供的融资及另行提供的担保是否受禁。
合规融资融券按该笔融资自身核实，不能用另一笔业务替代。 -/
@[legal_model] def relatedBan :
    LegalModel (FactStatus → (Tie → FactStatus) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 123 "2"
       "证券公司除依照规定为其客户提供融资融券外，不得为其股东或者股东的关联人提供融资或者担保。"
     methods := [.literal]
     conclusion := "客户身份和本笔融资属于依规融资融券共同构成例外，不能延及独立担保。"
     scopeNote := "仅核本款禁令，不认定客户有权开户或融资。"
     externalFacts := ["公司身份、股东及股东关联人关系、客户身份、融资融券性质及除客户身份外的合规要件。"] },
   fun company relation customer compliantMargin =>
     if company = .established then
       let related := (relation .shareholder).or (relation .shareholderAffiliate)
       (related.and (customer.and compliantMargin).not, related)
     else (.undetermined, .undetermined)⟩

theorem broker_related_guarantee (r : Tie → FactStatus) (c m : FactStatus) :
    ((relatedBan.expected .established r c m).2 = .established ↔
      r .shareholder = .established ∨ r .shareholderAffiliate = .established) ∧
    ((relatedBan.expected .established r c m).2 = .negated ↔
      r .shareholder = .negated ∧ r .shareholderAffiliate = .negated) := by
  simp only [relatedBan, ite_true]
  cases r .shareholder <;> cases r .shareholderAffiliate <;> decide

theorem broker_margin_exception (r : Tie → FactStatus) (c m : FactStatus) :
    let bans := relatedBan.expected .established r c m
    (bans.1 = .established ↔ bans.2 = .established ∧ (c = .negated ∨ m = .negated)) ∧
    (bans.1 = .negated ↔ bans.2 = .negated ∨ (c = .established ∧ m = .established)) := by
  simp only [relatedBan, ite_true]
  cases (r .shareholder).or (r .shareholderAffiliate) <;> cases c <;> cases m <;> decide

theorem broker_unverified_company (s a l : FactStatus) (d : Option Nat)
    (f : SubjectMatter → FactStatus) (r : Tie → FactStatus) (h : s ≠ .established) :
    licenceCheck.expected s d l = (.undetermined, .undetermined) ∧
    businessAccess.expected s a l = .undetermined ∧
    changeReview.expected s f a = (.undetermined, .undetermined) ∧
    relatedBan.expected s r a l = (.undetermined, .undetermined) := by
  simp [licenceCheck, businessAccess, changeReview, relatedBan, h]

-- 按原文顺序同时锁定主引与全部辅引位置。
example :
    let readings := [nameBan.reading, licenceCheck.reading, categories.reading, businessAccess.reading,
      capitalFloor.reading, adjustment.reading, matters.reading, changeReview.reading,
      ties.reading, relatedBan.reading]
    (readings.map fun r => (r.source :: r.supporting.map (·.source)).map
      (fun s => (s.provision.article, s.provision.paragraph))) =
      [[(118,"2")], [(119,"3")],
       [(120,"1"), (120,"1.1"), (120,"1.2"), (120,"1.3"), (120,"1.4"),
        (120,"1.5"), (120,"1.6"), (120,"1.7"), (120,"1.8")],
       [(120,"1"), (120,"1.1"), (120,"1.2"), (120,"1.3"), (120,"1.4"),
        (120,"1.5"), (120,"1.6"), (120,"1.7"), (120,"1.8")],
       [(121,"1"), (120,"1")], [(121,"2"), (121,"1")],
       [(122,"1")], [(122,"1"), (122,"1")], [(123,"2")], [(123,"2")]] := by rfl

end CnLaw.Semantics.SecuritiesCompany.BusinessAccess

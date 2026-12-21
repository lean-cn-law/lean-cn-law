import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国证券法》上市公司收购中的交易与后续义务
2019-12-28 修订公布，2020-03-01 施行。第70、72、74至76条及第77条第2款。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html

依次核对要约期交易、协议保管、届满后的股东保护、完成后的限售期间、换股与报告。
每次核同一交易或重组。主体或事实记录不适格时退回待核。否定只及所问要件。
-/
namespace CnLaw.Semantics.ListedTakeover
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- scope 核定所查主体、标的和记录一致性。范围外或相互矛盾均不能作实体判断。 -/
@[legal_model] def inScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

theorem takeover_scope_result (s r : FactStatus) :
    inScope s r = if s ≠ .established then .undetermined else r := by
  cases s <;> rfl

/-- 第一项是卖出禁令是否适用。其后两项针对拟买入方案，分别按并列禁令、累积要件核对。 -/
@[legal_model] def offerTrades :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 70 "1"
       "采取要约收购方式的，收购人在收购期限内，不得卖出被收购公司的股票，也不得采取要约规定以外的形式和超出要约的条件买入被收购公司的股票。"
     methods := [.literal]
     conclusion := "卖出禁令独立。买入句的和可连接两种各自受禁的偏离，也可连接同一次买入须兼具的特征，分别计算。"
     scopeNote := "只核收购期限内的要约收购规则，不裁定读法优先或实际成交。"
     externalFacts := ["要约收购人和目标股票、是否在期内、拟买入形式在要约外、条件超出要约。"] },
   fun scope active form terms =>
     (inScope scope active, inScope scope (active.and (form.or terms)),
       inScope scope (active.and (form.and terms)))⟩

/-- 范围外不下判断。确定不在期内则三项禁令均不由本条触发。 -/
theorem tender_trade_scope (s a f t : FactStatus) :
    (s ≠ .established → offerTrades.expected s a f t =
      (.undetermined, .undetermined, .undetermined)) ∧
    offerTrades.expected .established .negated f t = (.negated, .negated, .negated) ∧
    (offerTrades.expected .established a f t).1 = a := by
  cases s <;> exact ⟨by simp [offerTrades, inScope], rfl, rfl⟩

theorem tender_purchase_conditions (a f t : FactStatus) :
    ((offerTrades.expected .established a f t).2.1 = .established ↔
      a = .established ∧ (f = .established ∨ t = .established)) ∧
    ((offerTrades.expected .established a f t).2.1 = .negated ↔
      a = .negated ∨ (f = .negated ∧ t = .negated)) ∧
    ((offerTrades.expected .established a f t).2.2 = .established ↔
      a = .established ∧ f = .established ∧ t = .established) ∧
    ((offerTrades.expected .established a f t).2.2 = .negated ↔
      a = .negated ∨ f = .negated ∨ t = .negated) := by
  cases a <;> cases f <;> cases t <;> decide

/-- 在期内，只有一项肯定、另一项否定才会得到相反的确定结论。 -/
theorem tender_opposite_results (f t : FactStatus) :
    (offerTrades.expected .established .established f t).2 = (.established, .negated) ↔
      (f = .established ∧ t = .negated) ∨ (t = .established ∧ f = .negated) := by
  cases f <;> cases t <;> decide

theorem tender_purchase_disagreement :
    Interpretation.DisagreeOn (fun p : FactStatus × FactStatus =>
      p.1 ≠ .undetermined ∧ p.2 ≠ .undetermined)
      (fun p => (offerTrades.expected .established .established p.1 p.2).2.1 = .established)
      (fun p => (offerTrades.expected .established .established p.1 p.2).2.2 = .established) := by
  exact ⟨(.established, .negated), by decide, .inl ⟨rfl, by decide⟩⟩

theorem tender_pending_form (t : FactStatus) :
    (offerTrades.expected .established .established .undetermined t).2 =
      (if t = .established then .established else .undetermined,
       if t = .negated then .negated else .undetermined) := by
  cases t <;> decide

/-- 同一拟买入方案。holds 只表示禁令成立，否定和待核仍由三值分量区分。 -/
@[legal_model] structure TenderPurchase where
  scope : FactStatus
  active : FactStatus
  form : FactStatus
  terms : FactStatus

@[legal_model] def separateBans : Interpretation.Candidate TenderPurchase where
  id := "cn_03_013.70.separateBans"
  provisionId := "cn_03_013.70"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国证券法》（2019年修订）第七十条"
             effectiveDate := some 20200301
             scopeNote := "期内要约收购人拟买入目标股票，按两项并列禁令理解，任一偏离即足。" }
  status := .unverified
  applies := fun p => p.scope = .established ∧ p.active = .established
  holds := fun p => p.scope = .established ∧ p.active = .established ∧
    (p.form = .established ∨ p.terms = .established)

@[legal_model] def cumulativeConditions : Interpretation.Candidate TenderPurchase where
  id := "cn_03_013.70.cumulativeConditions"
  provisionId := "cn_03_013.70"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国证券法》（2019年修订）第七十条"
             effectiveDate := some 20200301
             scopeNote := "期内要约收购人拟买入目标股票，按同一买入的累积要件理解，须两项均偏离。" }
  status := .unverified
  applies := fun p => p.scope = .established ∧ p.active = .established
  holds := fun p => p.scope = .established ∧ p.active = .established ∧
    p.form = .established ∧ p.terms = .established

@[legal_model] def purchaseCandidates :
    LegalModel (Interpretation.Candidate TenderPurchase × Interpretation.Candidate TenderPurchase) :=
  ⟨offerTrades.reading, separateBans, cumulativeConditions⟩

theorem tender_candidate_binding :
    purchaseCandidates.expected.1 = separateBans ∧
    purchaseCandidates.expected.2 = cumulativeConditions ∧
    separateBans.id = "cn_03_013.70.separateBans" ∧
    cumulativeConditions.id = "cn_03_013.70.cumulativeConditions" ∧
    separateBans.provisionId = "cn_03_013.70" ∧
    cumulativeConditions.provisionId = "cn_03_013.70" ∧
    separateBans.basis.effectiveDate = some 20200301 ∧
    cumulativeConditions.basis.effectiveDate = some 20200301 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tender_candidate_branches (s a f t : FactStatus) :
    (separateBans.applies ⟨s, a, f, t⟩ ↔ s = .established ∧ a = .established) ∧
    (cumulativeConditions.applies ⟨s, a, f, t⟩ ↔ s = .established ∧ a = .established) ∧
    (separateBans.holds ⟨s, a, f, t⟩ ↔ (offerTrades.expected s a f t).2.1 = .established) ∧
    (cumulativeConditions.holds ⟨s, a, f, t⟩ ↔ (offerTrades.expected s a f t).2.2 = .established) ∧
    (offerTrades.expected s a f t).1 = (if s = .established then a else .undetermined) := by
  refine ⟨Iff.rfl, Iff.rfl, ?_⟩
  by_cases hs : s = .established
  · subst s
    obtain ⟨h₁, _, h₂, _⟩ := tender_purchase_conditions a f t
    simp only [separateBans, cumulativeConditions, true_and, h₁, h₂, ite_true]
    rfl
  · rw [(tender_trade_scope s a f t).1 hs]
    simp [separateBans, cumulativeConditions, hs]

/-- 仅形式偏离时对调候选会把一真一假颠倒。两项均偏离时两说一致。 -/
theorem tender_candidate_outcomes (t : FactStatus) :
    purchaseCandidates.expected.1.holds ⟨.established, .established, .established, t⟩ ∧
    (purchaseCandidates.expected.2.holds ⟨.established, .established, .established, t⟩ ↔
      t = .established) ∧
    offerTrades.expected .established .established .established t =
      (.established, .established, t) := by
  cases t <;> simp [purchaseCandidates, separateBans, cumulativeConditions] <;> rfl

example : offerTrades.expected .established .established .established .negated =
    (.established, .established, .negated) ∧
    offerTrades.expected .established .established .established .established =
    (.established, .established, .established) := by decide

theorem tender_candidates_unverified (day : Nat) (p : TenderPurchase) (outcome : Prop) :
    purchaseCandidates.expected.1.status = .unverified ∧
    purchaseCandidates.expected.2.status = .unverified ∧
    ¬ Interpretation.ConclusionAt
      [purchaseCandidates.expected.1, purchaseCandidates.expected.2] day p outcome := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  obtain ⟨c, hc, eligible⟩ := h.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact Bool.false_ne_true eligible.1

/-- 核对拟议安排是否完整落入明示许可，不把未采用该安排当作违法。 -/
@[legal_model] def custodyPlan : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 72 "1"
       "采取协议收购方式的，协议双方可以临时委托证券登记结算机构保管协议转让的股票，并将资金存放于指定的银行。"
     methods := [.literal]
     conclusion := "可以赋予选择，核对并字连接的股票保管和资金存放两部分是否齐备。"
     scopeNote := "不裁定仅采用一项的效力。"
     externalFacts := ["协议收购双方、协议转让股票拟临时委托证券登记结算机构保管、资金拟存指定银行。"] },
   fun parties custody bank => inScope parties (custody.and bank)⟩

theorem takeover_custody_test (s c b : FactStatus) :
    custodyPlan.expected s c b =
      if s ≠ .established then .undetermined
      else if c = .negated ∨ b = .negated then .negated
      else if c = .established ∧ b = .established then .established else .undetermined := by
  cases s <;> cases c <;> cases b <;> decide

/-- 依次为交易所终止上市义务和余股股东按同等条件出售的权利。
收购人对该项出售负收购义务，不以已经办妥退市为前提。 -/
@[legal_model] def residualExit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 74 "1"
       "收购期限届满，被收购公司股权分布不符合证券交易所规定的上市交易要求的，该上市公司的股票应当由证券交易所依法终止上市交易；其余仍持有被收购公司股票的股东，有权向收购人以收购要约的同等条件出售其股票，收购人应当收购。"
     methods := [.literal]
     conclusion := "分号前后共用届满和分布不达标两项条件，余股出售权还须仍持股。"
     scopeNote := "只核权利触发，不推算无要约时的交易条件，不判断是否已经行权或完成收购。"
     externalFacts := ["所查上市公司收购、期限届满、股权分布符合上市要求、所查股东仍持有余股。"] },
   fun scope expired compliant holds =>
     let delist := expired.and compliant.not
     (inScope scope delist, inScope scope (delist.and holds))⟩

theorem takeover_delist_test (s e c h : FactStatus) :
    (residualExit.expected s e c h).1 =
      if s ≠ .established then .undetermined
      else if e = .negated ∨ c = .established then .negated
      else if e = .established ∧ c = .negated then .established else .undetermined := by
  cases s <;> cases e <;> cases c <;> rfl

theorem takeover_residual_right (e c h : FactStatus) :
    (residualExit.expected .established e c h).2 =
      if e = .negated ∨ c = .established ∨ h = .negated then .negated
      else if e = .established ∧ c = .negated ∧ h = .established then .established
      else .undetermined := by
  cases e <;> cases c <;> cases h <;> decide

theorem takeover_residual_scope_unconfirmed (s e c h : FactStatus) (hs : s ≠ .established) :
    (residualExit.expected s e c h).2 = .undetermined := by
  simp only [residualExit, inScope, hs, ite_false]

example : (residualExit.expected .established .established .negated .established).2 = .established ∧
    (residualExit.expected .undetermined .established .negated .established).2 = .undetermined := by decide

@[legal_model] def changeForm : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 74 "2"
       "收购行为完成后，被收购公司不再具备股份有限公司条件的，应当依法变更企业形式。"
     methods := [.literal]
     conclusion := "变更义务取决于收购完成及公司条件丧失，不能用上市要求替代公司条件。"
     scopeNote := "不选择变更后的企业形式。"
     externalFacts := ["被收购公司、收购完成、仍具备股份有限公司条件。"] },
   fun target done qualifies => inScope target (done.and qualifies.not)⟩

theorem takeover_form_after_completion (d q : FactStatus) :
    changeForm.expected .established d q =
      if d = .negated ∨ q = .established then .negated
      else if d = .established ∧ q = .negated then .established else .undetermined := by
  cases d <;> cases q <;> decide

theorem takeover_form_scope_unconfirmed (s d q : FactStatus) (hs : s ≠ .established) :
    changeForm.expected s d q = .undetermined := by
  simp only [changeForm, inScope, hs, ite_false]

example : changeForm.expected .established .established .negated = .established ∧
    changeForm.expected .undetermined .established .negated = .undetermined := by decide

/-- 以完成日为零点，elapsed 为已核定的完成次日起累计自然日数。零表示完成日，
仅凭日期无法判断当日先后。十八个月按公历对应日计算，无对应日取月末。 -/
@[legal_model] def lockWindow : LegalModel (FactStatus → Option Ymd → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 75 "1"
       "在上市公司收购中，收购人持有的被收购的上市公司的股票，在收购行为完成后的十八个月内不得转让。"
     methods := [.literal]
     conclusion := "完成后起算，内含末日。计算禁止转让的基础期间，期间外不推出交易获准。"
     scopeNote := "只核期间，不判断特别转让安排、其他限售事由或实际解禁手续。"
     assumptions := ["完成日不计，按对应日截止，不作休假顺延。"]
     externalFacts := ["收购人持有的目标上市公司股票、完成日及其后经过的日数。"] },
   fun scope start elapsed => inScope scope <|
     match start, elapsed with
     | some d, some (n + 1) =>
       match d.addMonthsClamped? 18 with
       | some last => .ofBool (decide (d.toOrdinal + n + 1 ≤ last.toOrdinal))
       | none => .undetermined
     | _, _ => .undetermined⟩

theorem takeover_lock_missing (s : FactStatus) (d : Option Ymd) (n : Option Nat) :
    lockWindow.expected s none n = .undetermined ∧
    lockWindow.expected s d none = .undetermined ∧
    lockWindow.expected s d (some 0) = .undetermined := by
  cases s <;> cases d <;> exact ⟨rfl, rfl, rfl⟩

theorem takeover_lock_invalid (s : FactStatus) (d : Ymd) (bad : d.valid = false) (n : Option Nat) :
    lockWindow.expected s (some d) n = .undetermined := by
  cases s <;> cases n with
  | none => rfl
  | some k => cases k <;> simp [lockWindow, inScope, Ymd.addMonthsClamped?, bad]

/-- 对任意有效完成日及其后正日数，以两日期的序数差独立刻画期间。 -/
theorem takeover_lock_duration (d last : Ymd) (n : Nat)
    (endDate : d.addMonthsClamped? 18 = some last) :
    lockWindow.expected .established (some d) (some (n + 1)) =
      if n < last.toOrdinal - d.toOrdinal then .established else .negated := by
  by_cases h : d.toOrdinal + n + 1 ≤ last.toOrdinal
  · have h' : n < last.toOrdinal - d.toOrdinal := by omega
    simp [lockWindow, inScope, endDate, h, h', FactStatus.ofBool]
  · have h' : ¬ n < last.toOrdinal - d.toOrdinal := by omega
    simp [lockWindow, inScope, endDate, h, h', FactStatus.ofBool]

theorem takeover_lock_neighbors (d last : Ymd) (n : Nat)
    (endDate : d.addMonthsClamped? 18 = some last)
    (spanDays : last.toOrdinal - d.toOrdinal = n + 2) :
    lockWindow.expected .established (some d) (some (n + 1)) = .established ∧
    lockWindow.expected .established (some d) (some (n + 2)) = .established ∧
    lockWindow.expected .established (some d) (some (n + 3)) = .negated := by
  rw [takeover_lock_duration d last n endDate, takeover_lock_duration d last (n+1) endDate,
      takeover_lock_duration d last (n+2) endDate, spanDays]
  simp

theorem takeover_lock_scope_unconfirmed (s : FactStatus) (d : Option Ymd) (n : Option Nat)
    (hs : s ≠ .established) :
    lockWindow.expected s d n = .undetermined := by
  simp only [lockWindow, inScope, hs, ite_false]

example : lockWindow.expected .established (some ⟨2022, 8, 31⟩) (some 1) = .established ∧
    lockWindow.expected .undetermined (some ⟨2022, 8, 31⟩) (some 1) = .undetermined := by decide

-- 2022-08-31 加十八个月落在闰年二月末，次日已越过基础期间。
example : lockWindow.expected .established (some ⟨2022, 8, 31⟩) (some 547) = .established ∧
    lockWindow.expected .established (some ⟨2022, 8, 31⟩) (some 548) = .negated := by decide

@[legal_model] def replacement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 76 "1"
       "收购行为完成后，收购人与被收购公司合并，并将该公司解散的，被解散公司的原有股票由收购人依法更换。"
     methods := [.literal]
     conclusion := "收购完成后合并且解散目标公司，才触发本款收购人更换原股票的义务。"
     scopeNote := "合并及解散按完成后的同一安排核定，否认完成却肯定后续事件时待核。"
     externalFacts := ["收购人与目标公司原股票、收购完成、随后合并、并将目标公司解散。"] },
   fun scope done merged dissolved =>
     if done = .negated ∧ (merged = .established ∨ dissolved = .established) then .undetermined
     else inScope scope (done.and (merged.and dissolved))⟩

theorem takeover_exchange_test (d m x : FactStatus) :
    replacement.expected .established d m x =
      if d = .negated ∧ (m = .established ∨ x = .established) then .undetermined
      else if d = .negated ∨ m = .negated ∨ x = .negated then .negated
      else if d = .established ∧ m = .established ∧ x = .established then .established
      else .undetermined := by
  cases d <;> cases m <;> cases x <;> decide

theorem takeover_exchange_scope_unconfirmed (s d m x : FactStatus) (hs : s ≠ .established) :
    replacement.expected s d m x = .undetermined := by
  simp only [replacement, inScope, hs, ite_false, ite_self]

example : replacement.expected .established .established .established .established = .established ∧
    replacement.expected .undetermined .established .established .established = .undetermined := by decide

/-- 已核定完成后实际履行的计入日数。未核履行时间不推定迟延。 -/
@[legal_model] def withinFifteen : Option Nat → FactStatus
  | none => .undetermined
  | some n => .ofBool (decide (n ≤ 15))

theorem takeover_fifteen_result (n : Option Nat) :
    withinFifteen n = match n with
      | none => .undetermined
      | some k => if k < 16 then .established else .negated := by
  cases n with
  | none => rfl
  | some k =>
    by_cases h : k ≤ 15 <;> simp [withinFifteen, FactStatus.ofBool, h, Nat.lt_succ_iff]

/-- 第一项是义务触发，第二项是三项均按期完成。尚未触发时不评价履行。 -/
@[legal_model] def completionReport :
    LegalModel (FactStatus → FactStatus → Option Nat → Option Nat → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 76 "2"
       "收购行为完成后，收购人应当在十五日内将收购情况报告国务院证券监督管理机构和证券交易所，并予公告。"
     methods := [.literal]
     conclusion := "完成即触发。向监管机构、交易所分别报告并公告均受十五日上限约束，含本数。"
     scopeNote := "只核实际履行的时限，不推断尚未查到记录的行为是否遗漏。"
     assumptions := ["日数从收购完成起依法核定，零表示完成后当日。尚未完成却填入履行日数视为矛盾。"]
     externalFacts := ["收购人、完成状态、向监管机构和交易所报告及公告各自的计入日数，含起算及顺延认定。"] },
   fun scope done regulator exchange notice =>
     if scope ≠ .established then (.undetermined, .undetermined)
     else if done = .established then
       (.established, FactStatus.all [withinFifteen regulator, withinFifteen exchange, withinFifteen notice])
     else if regulator = none ∧ exchange = none ∧ notice = none then (done, .undetermined)
     else (.undetermined, .undetermined)⟩

theorem takeover_report_unready (s d : FactStatus) (r x a : Option Nat)
    (h : s ≠ .established ∨ d ≠ .established) :
    completionReport.expected s d r x a =
      if s = .established ∧ d = .negated ∧ r = none ∧ x = none ∧ a = none
      then (.negated, .undetermined) else (.undetermined, .undetermined) := by
  cases s <;> cases d <;> simp_all [completionReport]

theorem takeover_report_deadline (r x a : Nat) :
    completionReport.expected .established .established (some r) (some x) (some a) =
      (.established, if max r (max x a) < 16 then .established else .negated) := by
  by_cases hr : r ≤ 15 <;> by_cases hx : x ≤ 15 <;> by_cases ha : a ≤ 15 <;>
    simp [completionReport, withinFifteen, hr, hx, ha, FactStatus.ofBool, FactStatus.all] <;>
    split <;> first | rfl | omega

theorem takeover_report_incomplete (r x a : Option Nat) (h : r = none ∨ x = none ∨ a = none) :
    completionReport.expected .established .established r x a =
      (.established, if (∃ n, r = some n ∧ 15 < n) ∨ (∃ n, x = some n ∧ 15 < n) ∨
          (∃ n, a = some n ∧ 15 < n) then .negated else .undetermined) := by
  classical
  cases r <;> cases x <;> cases a <;> simp_all [completionReport, withinFifteen, FactStatus.all,
    FactStatus.ofBool] <;> (repeat' split) <;> first | rfl | simp_all only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

/-- 分别核对触发与履行。已完成时，任何一项逾期都足以否定全部按期。 -/
theorem takeover_report_components (s d : FactStatus) (r x a : Option Nat) :
    (completionReport.expected s d r x a).1 =
      (if s ≠ .established then .undetermined
       else if d = .established then .established
       else if r = none ∧ x = none ∧ a = none then d else .undetermined) ∧
    (completionReport.expected s d r x a).2 =
      (if s ≠ .established ∨ d ≠ .established then .undetermined
       else if withinFifteen r = .negated ∨ withinFifteen x = .negated ∨
          withinFifteen a = .negated then .negated
       else if withinFifteen r = .established ∧ withinFifteen x = .established ∧
          withinFifteen a = .established then .established else .undetermined) := by
  by_cases h : s ≠ .established ∨ d ≠ .established
  · rw [takeover_report_unready s d r x a h]
    cases s <;> cases d <;> simp_all <;> split <;> decide
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp [completionReport]
    generalize withinFifteen r = u, withinFifteen x = v, withinFifteen a = w
    cases u <;> cases v <;> cases w <;> decide

/-- 第77条第2款的公司报告并公告义务，不沿用收购人的十五日。 -/
@[legal_model] def restructuring : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 77 "2"
       "上市公司分立或者被其他公司合并，应当向国务院证券监督管理机构报告，并予公告。"
     methods := [.literal]
     conclusion := "分立和被其他公司合并是独立触发事由，任一成立即须向监管机构报告并公告。"
     scopeNote := "限上市公司作为报告主体，不确定具体履行期限。"
     externalFacts := ["上市公司、分立、被其他公司合并。"] },
   fun listed division absorbed => inScope listed (division.or absorbed)⟩

theorem takeover_company_reporting (s d a : FactStatus) :
    restructuring.expected s d a =
      if s ≠ .established then .undetermined
      else if d = .established ∨ a = .established then .established
      else if d = .negated ∧ a = .negated then .negated else .undetermined := by
  cases s <;> cases d <;> cases a <;> decide

-- 完成后向两个报告对象分别报送，公告早一天、末日或晚一天。
example : ∀ d ∈ [14, 15, 16],
    (completionReport.expected .established .established (some 0) (some 15) (some d)).2 =
      if d = 16 then .negated else .established := by decide

example :
    [offerTrades.reading.source.provision, custodyPlan.reading.source.provision,
     residualExit.reading.source.provision, changeForm.reading.source.provision,
     lockWindow.reading.source.provision, replacement.reading.source.provision,
     completionReport.reading.source.provision, restructuring.reading.source.provision].map
      (fun p => (p.article, p.paragraph)) =
      [(70, "1"), (72, "1"), (74, "1"), (74, "2"), (75, "1"), (76, "1"), (76, "2"), (77, "2")] := rfl

end CnLaw.Semantics.ListedTakeover

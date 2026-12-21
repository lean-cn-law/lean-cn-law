import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国道路交通安全法》处罚条件、现场程序和裁决权限
2021-04-29 施行的第三次修正文本，第98、99、100、107、108、110、111条选款。
https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html

按同一事件逐项核对。先查车辆、罚款和并处条件，再分开核对决定、收缴和裁决。
金额用分。否定仅指该项条件不成立。证据冲突按未核定输入，不能从单项结果推出完整处罚。
-/

namespace CnLaw.Semantics.TrafficSanctions.DecisionProcedure
open CnLaw CnLaw.Organization

/-- 对同一对象的两类身份逐一核实，允许兼具。 -/
@[legal_model, legal_non_action] inductive Keeper where
  | owner | manager
  deriving DecidableEq, Repr

@[legal_model] def keepers : LegalModel (List Keeper) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 98 "1" "机动车所有人、管理人"
     methods := [.literal]
     conclusion := "任一身份即可进入本款主体范围。"
     scopeNote := "只列投保义务涉及的主体。" },
   [.owner, .manager]⟩

@[legal_model] def keeperTerms : LegalModel.EnumerationMapping keepers :=
  { entries := [("机动车所有人", [.owner]), ("管理人", [.manager])] }

/-- 首项为原始未投保触发，次项为现时扣留依据，末项为拟处罚款的倍数核对。 -/
@[legal_model] def uninsured :
    LegalModel ((Keeper → FactStatus) → FactStatus → FactStatus → Option Nat → Nat →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 98 "1"
       "机动车所有人、管理人未按照国家规定投保机动车第三者责任强制保险的，由公安机关交通管理部门扣留车辆至依照规定投保后，并处依照规定投保最低责任限额应缴纳的保险费的二倍罚款。"
     methods := [.literal]
     conclusion := "补保终止本款扣留依据，不消去原违法的并处罚款。"
     scopeNote := "只核公安机关交通管理部门的本款依据，主体未确认时不作处置判断。"
     externalFacts := ["身份、原未依法投保、其后已依规投保、最低责任限额应缴保险费、拟罚款。"] },
   fun role breach cured premium fine =>
     let covered := (keepers.expected.map role).foldr FactStatus.or .negated
     let amount := match premium with
       | none => FactStatus.undetermined
       | some p => FactStatus.ofBool (decide (fine = p * 2))
     if covered = .established then (breach, breach.and cured.not, breach.and amount)
     else (.undetermined, .undetermined, .undetermined)⟩

theorem insurance_role_gate (r : Keeper → FactStatus) (b c : FactStatus) (p : Option Nat) (f : Nat) :
    (uninsured.expected r b c p f).1 =
      if r .owner = .established ∨ r .manager = .established then b else .undetermined := by
  simp only [uninsured, keepers, List.map, List.foldr]
  cases r .owner <;> cases r .manager <;> rfl

theorem insurance_cure_split (r : Keeper → FactStatus) (b c : FactStatus) (p f : Nat) :
    (uninsured.expected r b c (some p) f).2 =
      if r .owner = .established ∨ r .manager = .established then
        (b.and c.not, if f = p + p then b else .negated)
      else (.undetermined, .undetermined) := by
  have gate : (keepers.expected.map r).foldr FactStatus.or .negated = .established ↔
      r .owner = .established ∨ r .manager = .established := by
    simp only [keepers, List.map, List.foldr]
    cases r .owner <;> cases r .manager <;> decide
  by_cases h : f = p + p
  · simp [uninsured, gate, Nat.mul_two, h, FactStatus.ofBool, FactStatus.and_established,
      apply_ite Prod.snd]
  · have hn : b.and .negated = .negated := by cases b <;> rfl
    simp [uninsured, gate, Nat.mul_two, h, FactStatus.ofBool, hn, apply_ite Prod.snd]

theorem insurance_missing_base (r : Keeper → FactStatus) (b c : FactStatus) (f : Nat) :
    (uninsured.expected r b c none f).2.2 =
      if b = .negated ∧ (r .owner = .established ∨ r .manager = .established)
      then .negated else .undetermined := by
  simp only [uninsured, keepers, List.map, List.foldr]
  cases r .owner <;> cases r .manager <;> cases b <;> rfl

/-- 现时扣留依据只取决于身份、原未投保事实和补保状态，与保费基数及拟罚金额无关。 -/
theorem insurance_retention_status (r : Keeper → FactStatus) (b c : FactStatus)
    (p : Option Nat) (f : Nat) :
    (uninsured.expected r b c p f).2.1 =
      if r .owner = .established ∨ r .manager = .established then b.and c.not
      else .undetermined := by
  simp only [uninsured, keepers, List.map, List.foldr]
  cases r .owner <;> cases r .manager <;> rfl

-- 若缺基数时直接沿用原违法状态，已补保和补保待核两种情形都会误判为仍有扣留依据。
example :
    let check := fun c => uninsured.expected
      (fun k => if k = .owner then .established else .negated) .established c none 190000
    check .established = (.established, .negated, .undetermined) ∧
    check .negated = (.established, .established, .undetermined) ∧
    check .undetermined = (.established, .undetermined, .undetermined) := by decide

/-- 第六项内部的两个要件。 -/
@[legal_model] def forcedPassage : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 99 "1.6"
       "（六）违反交通管制的规定强行通行，不听劝阻的；"
     methods := [.literal]
     conclusion := "违反管制强行通行还须不听劝阻。"
     scopeNote := "只核第六项。"
     externalFacts := ["违反管制强行通行、不听劝阻。"] },
   fun forced ignored => forced.and ignored⟩

/-- 两个独立输出分别检查罚款区间与可并处拘留的上限。日数为拟并处的正整数日。 -/
@[legal_model] def passageSanctions :
    LegalModel (FactStatus → FactStatus → Nat → Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 99 "1"
       "有下列行为之一的，由公安机关交通管理部门处二百元以上二千元以下罚款："
     methods := [.literal]
     supporting := [
       ⟨forcedPassage.reading.source, .relatedProvision, "第六项的事实条件。"⟩,
       ⟨.inEdition ⟨"cn_04_044", "2021-04-29"⟩ 99 "2"
        "有第一项、第三项、第五项至第八项情形之一的，可以并处十五日以下拘留。",
        .relatedProvision, "第六项属于可以并处拘留的情形。"⟩]
     conclusion := "以上、以下均含本数。罚款与拘留分别核对，零日不表示一次拘留。"
     scopeNote := "仅核第六项，不决定是否并处，不由罚款机关推定拘留裁决权。"
     externalFacts := ["第六项事实、拟罚款（分）及拟拘留日数。"] },
   fun forced ignored fine days =>
     let t := forcedPassage.expected forced ignored
     (t.and (.ofBool (decide (20000 ≤ fine ∧ fine ≤ 200000))),
      t.and (.ofBool (decide (0 < days ∧ days ≤ 15))))⟩

theorem passage_elements (a b : FactStatus) :
    (forcedPassage.expected a b = .established ↔ a = .established ∧ b = .established) ∧
    (forcedPassage.expected a b = .negated ↔ a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem passage_fine_and_custody (a b : FactStatus) (f d : Nat) :
    passageSanctions.expected a b f d =
      (if 19999 < f ∧ f < 200001 then forcedPassage.expected a b else .negated,
       if d ≠ 0 ∧ d < 16 then forcedPassage.expected a b else .negated) := by
  simp only [passageSanctions]
  apply Prod.ext
  · by_cases h : 20000 ≤ f ∧ f ≤ 200000
    · simp [h, show 19999 < f ∧ f < 200001 by omega, FactStatus.ofBool, FactStatus.and_established]
    · simp [h, show ¬(19999 < f ∧ f < 200001) by omega, FactStatus.ofBool]
      cases forcedPassage.expected a b <;> rfl
  · by_cases h : 0 < d ∧ d ≤ 15
    · simp [h, show d ≠ 0 ∧ d < 16 by omega, FactStatus.ofBool, FactStatus.and_established]
    · simp [h, show ¬(d ≠ 0 ∧ d < 16) by omega, FactStatus.ofBool]
      cases forcedPassage.expected a b <;> rfl

@[legal_model, legal_non_action] inductive VehicleGround where
  | assembled | scrap
  deriving DecidableEq, Repr

@[legal_model] def vehicleGrounds : LegalModel (List VehicleGround) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 100 "1"
       "拼装的机动车或者已达到报废标准的机动车"
     methods := [.literal]
     conclusion := "两种车辆条件可以重合，任一即可。"
     scopeNote := "只核车辆性质。" },
   [.assembled, .scrap]⟩

@[legal_model] def vehicleTerms : LegalModel.EnumerationMapping vehicleGrounds :=
  { entries := [("拼装的机动车", [.assembled]), ("已达到报废标准的机动车", [.scrap])] }

/-- 收缴并强制报废与驾驶人并处吊证的共同事实基础。 -/
@[legal_model] def roadUse :
    LegalModel (FactStatus → (VehicleGround → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 100 "1"
       "驾驶拼装的机动车或者已达到报废标准的机动车上道路行驶的，公安机关交通管理部门应当予以收缴，强制报废。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_04_044", "2021-04-29"⟩ 100 "2"
       "对驾驶前款所列机动车上道路行驶的驾驶人，处二百元以上二千元以下罚款，并吊销机动车驾驶证。",
       .relatedProvision, "驾驶人罚款并吊证沿用第一款车辆及驾驶条件。"⟩]
     conclusion := "两款共同要求上道路驾驶和至少一种车辆条件。"
     scopeNote := "只核共同触发事实，未核实际持证、罚款金额或出售。"
     externalFacts := ["同一驾驶人驾驶该车上道路、拼装、达到报废标准。"] },
   fun drove facts => drove.and ((vehicleGrounds.expected.map facts).foldr FactStatus.or .negated)⟩

theorem condemned_vehicle_use (d : FactStatus) (v : VehicleGround → FactStatus) :
    (roadUse.expected d v = .established ↔ d = .established ∧
      (v .assembled = .established ∨ v .scrap = .established)) ∧
    (roadUse.expected d v = .negated ↔ d = .negated ∨
      (v .assembled = .negated ∧ v .scrap = .negated)) := by
  simp only [roadUse, vehicleGrounds, List.map, List.foldr]
  cases d <;> cases v .assembled <;> cases v .scrap <;> decide

/-- 单处罚款的现场决定。零分不构成一笔罚款，金额未明另列。 -/
@[legal_model] def spotFine : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 107 "1"
       "对道路交通违法行为人予以警告、二百元以下罚款，交通警察可以当场作出行政处罚决定，并出具行政处罚决定书。"
     methods := [.literal]
     conclusion := "罚款路径含二百元，交通警察可当场决定并出具决定书。"
     scopeNote := "仅看单处罚款的主体及金额条件，不推及并罚、警告、文书履行或收款。"
     externalFacts := ["作决定者是否交通警察、对道路交通违法行为人的拟罚金额。"] },
   fun officer fine => if officer = .established then
     match fine with
     | none => .undetermined
     | some n => .ofBool (decide (0 < n ∧ n ≤ 20000))
     else .undetermined⟩

theorem spot_fine_cent_limit (o : FactStatus) (f : Nat) :
    spotFine.expected o (some f) =
      if o = .established then
        if f ≠ 0 ∧ f < 20001 then .established else .negated
      else .undetermined := by
  by_cases h : 0 < f ∧ f ≤ 20000
  · cases o <;> simp [spotFine, FactStatus.ofBool, h, show f ≠ 0 ∧ f < 20001 by omega]
  · cases o <;> simp only [spotFine, decide_eq_false h, FactStatus.ofBool, ite_eq_right (show ¬(f ≠ 0 ∧ f < 20001) by omega)] <;> rfl

theorem spot_fine_unknown (o : FactStatus) : spotFine.expected o none = .undetermined := by
  cases o <;> rfl

@[legal_model, legal_non_action] inductive Payer where
  | pedestrian | passenger | nonMotorDriver
  deriving DecidableEq, Repr

@[legal_model] def payers : LegalModel (List Payer) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 108 "2" "行人、乘车人和非机动车驾驶人"
     methods := [.literal]
     conclusion := "按违法时的身份核对其中一类。"
     scopeNote := "仅列本款当场收缴对象。" },
   [.pedestrian, .passenger, .nonMotorDriver]⟩

@[legal_model] def payerTerms : LegalModel.EnumerationMapping payers :=
  { entries := [("行人", [.pedestrian]), ("乘车人", [.passenger]), ("非机动车驾驶人", [.nonMotorDriver])] }

@[legal_model] def spotCollection : LegalModel (Option Payer → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 108 "2"
       "对行人、乘车人和非机动车驾驶人的罚款，当事人无异议的，可以当场予以收缴罚款。"
     methods := [.literal]
     conclusion := "本款对象已核实且无异议才得出可当场收缴。"
     scopeNote := "已有罚款。其他身份或身份不清均不判断收缴权限，不推定已经缴款。"
     externalFacts := ["本款身份、是否提出异议。"] },
   fun payer objection => match payer with
     | none => .undetermined
     | some p => if p ∈ payers.expected then objection.not else .undetermined⟩

theorem traffic_collection_objection (p : Option Payer) (o : FactStatus) :
    spotCollection.expected p o =
      if p = none then .undetermined else
      if o = .negated then .established else if o = .established then .negated else .undetermined := by
  cases p with
  | none => rfl
  | some p => cases p <;> cases o <;> decide

theorem decision_without_collection (p : Payer) (f : Nat) (h : 1 ≤ f ∧ f ≤ 20000) :
    spotFine.expected .established (some f) = .established ∧
    spotCollection.expected (some p) .established = .negated := by
  rw [spot_fine_cent_limit, traffic_collection_objection]
  simp [show f ≠ 0 ∧ f < 20001 by omega]

/-- 在接受处理期限的观察时点，分别核逾期未处理与无正当理由的吊证条件。 -/
@[legal_model] def missedAppearance :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 110 "2"
       "道路交通违法行为人应当在十五日内到公安机关交通管理部门接受处理。无正当理由逾期未接受处理的，吊销机动车驾驶证。"
     methods := [.literal]
     conclusion := "十五日内含本数。逾期且仍未接受处理还要无正当理由才触发本句吊证条件。"
     scopeNote := "仅限本款应接受处理的违法行为人。不判断此前已经发生的逾期后果或实际吊证。"
     assumptions := ["日序由外部依起算、顺延及届满时刻核定，第十六日起表示已过期限。"]
     externalFacts := ["法定日序、截至观察时是否已到交管部门接受处理、有无正当理由。"] },
   fun day appeared excused =>
     let late := match day with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (15 < n))
     let missed := late.and appeared.not
     (missed, missed.and excused.not)⟩

theorem appearance_limit_and_excuse (n : Nat) (a e : FactStatus) :
    missedAppearance.expected (some n) a e =
      if n ≤ 15 then (.negated, .negated) else (a.not, a.not.and e.not) := by
  by_cases h : n ≤ 15
  · simp [missedAppearance, h, Nat.not_lt.mpr h, FactStatus.ofBool]
    cases a <;> cases e <;> decide
  · simp [missedAppearance, h, Nat.lt_of_not_ge h, FactStatus.ofBool, FactStatus.established_and]

theorem appearance_clock_missing (a e : FactStatus) :
    missedAppearance.expected none a e =
      (if a = .established then .negated else .undetermined,
       if a = .established ∨ e = .established then .negated else .undetermined) := by
  cases a <;> cases e <;> decide

/-- 县、市公安局按共用后缀展开。 -/
@[legal_model, legal_non_action] inductive Decider where
  | countyBureau | cityBureau | branch | equivalent
  deriving DecidableEq, Repr

@[legal_model] def deciders : LegalModel (List Decider) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 111 "1"
       "县、市公安局、公安分局或者相当于县一级的公安机关"
     methods := [.literal]
     conclusion := "县、市分别修饰公安局，另列公安分局和相当于县一级的公安机关。"
     scopeNote := "只列本法拘留裁决机关类别。" },
   [.countyBureau, .cityBureau, .branch, .equivalent]⟩

@[legal_model] def deciderTerms : LegalModel.EnumerationMapping deciders :=
  { entries := [("县、市公安局", [.countyBureau, .cityBureau]), ("公安分局", [.branch]),
                ("相当于县一级的公安机关", [.equivalent])] }

/-- 前两项保留原罚款和拘留判断，第三项再核拘留裁决主体。 -/
@[legal_model] def custodyReview :
    LegalModel (FactStatus → FactStatus → Nat → Nat → Option Decider →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 111 "1"
       "对违反本法规定予以拘留的行政处罚，由县、市公安局、公安分局或者相当于县一级的公安机关裁决。"
     methods := [.literal, .systematic]
     supporting := [⟨passageSanctions.reading.source, .relatedProvision, "罚款区间。"⟩,
       ⟨forcedPassage.reading.source, .relatedProvision, "强行通行的事实基础。"⟩,
       ⟨.inEdition ⟨"cn_04_044", "2021-04-29"⟩ 99 "2"
        "有第一项、第三项、第五项至第八项情形之一的，可以并处十五日以下拘留。",
        .relatedProvision, "并处拘留的授权及上限。"⟩]
     conclusion := "并处条件不能代替裁决机关的身份核实。"
     scopeNote := "仅核第六项拘留路径，未核地域管辖及实际裁决。"
     externalFacts := ["第六项事实、拟罚款（分）、拟拘留日数、已核定的法定机关类别。其他或不明机关均不下裁决结论。"] },
   fun forced ignored fine days org =>
     let checks := passageSanctions.expected forced ignored fine days
     (checks.1, checks.2, match org with
       | none => .undetermined
       | some x => if x ∈ deciders.expected then checks.2 else .undetermined)⟩

theorem custody_authority_separate (a b : FactStatus) (f d : Nat) (o : Option Decider) :
    custodyReview.expected a b f d o =
      ((passageSanctions.expected a b f d).1, (passageSanctions.expected a b f d).2,
       if o = none then .undetermined else (passageSanctions.expected a b f d).2) := by
  cases o with
  | none => rfl
  | some x => cases x <;> rfl

example : custodyReview.expected .established .established 20000 15 none =
    (.established, .established, .undetermined) := by decide

example : missedAppearance.expected (some 16) .negated .undetermined =
    (.established, .undetermined) := by decide

example : uninsured.expected (fun _ => .negated) .established .established (some 1) 2 =
    (.undetermined, .undetermined, .undetermined) := by decide

-- 按条款顺序固定每个主引及其辅助引文的位置。
example :
    [keepers.reading, uninsured.reading, passageSanctions.reading, forcedPassage.reading,
     vehicleGrounds.reading, roadUse.reading, spotFine.reading, payers.reading,
     spotCollection.reading, missedAppearance.reading, deciders.reading, custodyReview.reading].map
      (fun r => ((r.source.provision.article, r.source.provision.paragraph),
        r.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)))) =
    [((98, "1"), []), ((98, "1"), []), ((99, "1"), [(99, "1.6"), (99, "2")]),
     ((99, "1.6"), []), ((100, "1"), []), ((100, "1"), [(100, "2")]),
     ((107, "1"), []), ((108, "2"), []), ((108, "2"), []), ((110, "2"), []),
     ((111, "1"), []), ((111, "1"), [(99, "1"), (99, "1.6"), (99, "2")])] := by rfl

end CnLaw.Semantics.TrafficSanctions.DecisionProcedure

import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国信托法》受托人选任、共同受托人僵局与辞任同意

2001-04-28 通过，2001-10-01 施行。本模块逐项核验第 13、31、38、40、49、52 条，
只处理条文已经列明的选任、共同决定、辞任同意与职责终止衔接，不推定信托文件内容，
也不把法院指定、监管批准等配套规则当作本法明文。

## 阅读导航

- `AppointmentCase`：第 13 条遗嘱信托受益人选任；
- `CoTrusteeCase`：第 31 条共同受托人意见不一致时的两种文义读法；
- `ResignationCase`：第 38 条辞任同意、第 40 条新受托人选任、第 49 条受益人
  诉讼路径与第 52 条信托存续；
- 各节末尾的兜底、规则与批准类定理仅作为修法/解释候选的数学对照，不表示现行法已经采纳。

金额、日期与身份均不进入本模块；`none` 表示尚未形成选任或尚未核定，
不表示法律已经作出否定判断。
-/

namespace CnLaw.Semantics.TrusteeDeadlock

open CnLaw CnLaw.Interpretation

/-! ## 一、第 13 条：遗嘱信托受托人选任 -/

section Appointment

variable {Trustee : Type} [DecidableEq Trustee]

/-- 本模块表示不同受托人选任对象的有限抽象类型，不限定现实受托人数量。 -/
@[legal_auxiliary "第13条模型区分不同受托人选任对象的有限抽象类型，不限定现实候选人数量"]
inductive ExampleTrustee where
  | first | second
  deriving DecidableEq, Repr

/-- 第 13 条第二款的选任输入。

`beneficiaryChoices` 逐人记录受益人是否已经作出选任；`none` 表示尚未选任。
`documentChoice` 记录遗嘱对选任另有规定时的指定，未规定时为 `none`。
-/
@[legal_model] structure AppointmentCase (Trustee : Type) where
  beneficiaryChoices : List (Option Trustee)
  documentChoice : Option Trustee := none

/-- 全体受益人选任同一人时成立。

空名单、任一受益人尚未选任，或选任对象不一致时均不成立。该函数只表达
“受益人另行选任”的一个必要共识边界，不补造本法未规定的多数决规则。
-/
@[legal_model] def unanimousChoice : List (Option Trustee) → Option Trustee
  | [] => none
  | some t :: rest =>
      if rest.all (fun x => x = some t) then some t else none
  | none :: _ => none

/-- 一致选任的完整刻画：首名受益人已选任 t，且其余受益人均选任同一人。 -/
theorem unanimousChoice_eq_some_iff (choices : List (Option Trustee)) (t : Trustee) :
    unanimousChoice choices = some t ↔
      ∃ rest, choices = some t :: rest ∧ rest.all (fun x => x = some t) = true := by
  cases choices with
  | nil => simp [unanimousChoice]
  | cons x xs =>
      cases x with
      | none => simp [unanimousChoice]
      | some u =>
          by_cases h : xs.all (fun x => x = some u)
          · simp only [unanimousChoice, h, ite_true, Option.some.injEq]
            constructor
            · intro hut
              subst hut
              exact ⟨xs, rfl, h⟩
            · rintro ⟨rest, heq, _⟩
              injection heq with hut _
              exact Option.some.inj hut
          · have hfalse : xs.all (fun x => x = some u) = false := by
              simpa using h
            simp only [unanimousChoice, hfalse, Bool.false_eq_true, ite_false]
            constructor
            · intro hnone
              cases hnone
            · rintro ⟨rest, heq, hall⟩
              injection heq with hut hxs
              have hut' : u = t := Option.some.inj hut
              subst hut'
              subst hxs
              rw [hall] at hfalse
              contradiction

/-- 第 13 条第二款：遗嘱另有规定时从其规定；未规定时由受益人一致选任。 -/
@[legal_model] def appoint (c : AppointmentCase Trustee) : Option Trustee :=
  match c.documentChoice with
  | some t => some t
  | none => unanimousChoice c.beneficiaryChoices

@[legal_model] def appointmentModel :
    LegalModel (AppointmentCase ExampleTrustee → Option ExampleTrustee) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 13, "2"⟩,
                   "遗嘱指定的人拒绝或者无能力担任受托人的，由受益人另行选任受托人；受益人为无民事行为能力人或者限制民事行为能力人的，依法由其监护人代行选任。遗嘱对选任受托人另有规定的，从其规定。"⟩
     methods := [.literal, .systematic]
     conclusion := "遗嘱对选任另有规定的，先从其规定；否则由受益人选任，全体受益人须形成同一选任才能使选任结果确定。"
     scopeNote := "仅核验第 13 条第二款的选任路径；模型以有限抽象类型区分不同人选，不限定现实受托人数量，也不补造受益人多数决、法院指定或监护人选任之外的程序。"
     supporting := [⟨⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 13, "1"⟩,
          "设立遗嘱信托，应当遵守继承法关于遗嘱的规定。"⟩,
          .relatedProvision, "第一款将遗嘱信托的设立要件转致继承法，第二款只处理受托人拒绝或无能力后的选任。"⟩]
     externalFacts := ["受益人是否已经依法作出选任意思，以及遗嘱是否另有选任规定，均由外部核定。"] },
   appoint⟩

/-- 遗嘱另有规定时，指定优先于受益人尚未形成的一致意见。 -/
theorem document_priority (c : AppointmentCase Trustee) (t : Trustee)
    (h : c.documentChoice = some t) :
    appoint c = some t := by
  simp [appoint, h]

/-- 遗嘱未另有规定时，全体受益人一致选任同一人即可确定受托人。 -/
theorem unanimous_appointment (c : AppointmentCase Trustee) (t : Trustee)
    (h : c.documentChoice = none)
    (hc : c.beneficiaryChoices = some t :: c.beneficiaryChoices.tail)
    (ht : c.beneficiaryChoices.tail.all (fun x => x = some t) = true) :
    appoint c = some t := by
  simp only [appoint, h]
  exact (unanimousChoice_eq_some_iff _ _).mpr ⟨_, hc, ht⟩

/-- 两名受益人选任不同对象时，第 13 条第二款本身不产生唯一受托人。 -/
theorem conflicting_beneficiaries_unresolved (first second : Trustee) (hne : first ≠ second) :
    appoint ⟨[some first, some second], none⟩ = none := by
  simp [appoint, unanimousChoice, Ne.symm hne]

/-- 存在受益人尚未选任时，其余受益人的一致意见也不能单独确定选任。 -/
theorem pending_beneficiary_unresolved (t : Trustee) :
    appoint ⟨[some t, none], none⟩ = none := by
  simp [appoint, unanimousChoice]

/-- 修法/解释候选：以法院或有权机关指定作为受益人僵局的兜底。 -/
@[legal_auxiliary "第13条修法/解释兜底对照，不是现行法明文"]
def appointWithFallback (fallback : Trustee) (c : AppointmentCase Trustee) : Option Trustee :=
  match appoint c with
  | some t => some t
  | none => some fallback

/-- 兜底指定可以消除第 13 条的选任僵局，但该规则并非现行第 13 条明文。 -/
theorem fallback_resolves (fallback : Trustee) (c : AppointmentCase Trustee) :
    ∃ t, appointWithFallback fallback c = some t := by
  cases h : appoint c with
  | some t => exact ⟨t, by simp [appointWithFallback, h]⟩
  | none => exact ⟨fallback, by simp [appointWithFallback, h]⟩

/-- 第 13 条僵局的合成见证：A、B 两名受益人分别选任不同的人。 -/
example : appoint (Trustee := ExampleTrustee)
    ⟨[some ExampleTrustee.first, some ExampleTrustee.second], none⟩ = none :=
  conflicting_beneficiaries_unresolved ExampleTrustee.first ExampleTrustee.second (by decide)

example : appoint (Trustee := ExampleTrustee)
    ⟨[some ExampleTrustee.first, some ExampleTrustee.first], none⟩ = some ExampleTrustee.first := by
  simp [appoint, unanimousChoice]

end Appointment

/-! ## 二、第 31 条：共同受托人意见不一致 -/

section CoTrustee

variable {Decision : Type} [DecidableEq Decision]

/-- 本模块表示不同决定内容的有限抽象类型，不限定现实决定种类。 -/
@[legal_auxiliary "第31条模型区分不同决定内容的有限抽象类型，不限定现实决定种类"]
inductive ExampleDecision where
  | first | second
  deriving DecidableEq, Repr

/-- 第 31 条第三款已经列明的三类决定主体。 -/
@[legal_model, legal_non_action] inductive Decider where
  | settlor | beneficiary | interestedParty
  deriving DecidableEq, Repr

@[legal_model] def deciderScope : LegalModel (List Decider) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 31, "3"⟩,
                   "共同受托人共同处理信托事务，意见不一致时，按信托文件规定处理；信托文件未规定的，由委托人、受益人或者其利害关系人决定。"⟩
     methods := [.literal]
     conclusion := "第 31 条第三款在信托文件未规定时列举委托人、受益人或者其利害关系人三类决定主体。"
     scopeNote := "只列三类主体，不补造主体之间的优先顺位或表决比例。" },
   [.settlor, .beneficiary, .interestedParty]⟩

@[legal_model] def deciderMapping : LegalModel.EnumerationMapping deciderScope :=
  { entries := [("委托人", [.settlor]), ("受益人", [.beneficiary]),
      ("其利害关系人", [.interestedParty])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 各决定主体对一项具体信托事务作出的决定；`none` 表示未作出决定，不表示拒绝。 -/
@[legal_model] structure CoTrusteeCase (Decision : Type) where
  settlorChoice : Option Decision := none
  beneficiaryChoice : Option Decision := none
  interestedChoice : Option Decision := none

/-- 第 31 条第三款未规定信托文件时的有效决定集合。 -/
@[legal_auxiliary "第31条第三款有效决定集合的计算辅助，不独立判断主体顺位或表决效力"]
def effectiveChoices (c : CoTrusteeCase Decision) : List Decision :=
  [c.settlorChoice, c.beneficiaryChoice, c.interestedChoice].filterMap id

/-- “任一主体决定”读法：每个已经作出的决定都进入有效决定集合。 -/
@[legal_model] def anyEffective (c : CoTrusteeCase Decision) (d : Decision) : Prop :=
  d ∈ effectiveChoices c

/-- “须共同决定”读法：已经作出的决定必须全部一致，否则没有决定。 -/
@[legal_model] def jointChoice (c : CoTrusteeCase Decision) : Option Decision :=
  match effectiveChoices c with
  | [] => none
  | d :: rest =>
      if rest.all (fun x => x = d) then some d else none

@[legal_model] def coTrusteeModel :
    LegalModel (CoTrusteeCase ExampleDecision → Option ExampleDecision) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 31, "3"⟩,
                   "共同受托人共同处理信托事务，意见不一致时，按信托文件规定处理；信托文件未规定的，由委托人、受益人或者其利害关系人决定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 31, "2"⟩,
          "共同受托人应当共同处理信托事务，但信托文件规定对某些具体事务由受托人分别处理的，从其规定。"⟩,
          .relatedProvision, "第二款要求共同处理信托事务，但允许信托文件对具体事务分别处理。"⟩]
     conclusion := "信托文件未规定且共同受托人意见不一致时，第三款只列举决定主体，没有明示并列主体之间的表决规则或顺位；本模型把“决定”抽象为对特定信托事务的决定。"
     scopeNote := "本模型采用共同决定读法作为保守执行规则，以有限抽象类型表示不同决定，同时另列任一文义候选；不主张任一读法已经取得有权解释效力。"
     externalFacts := ["信托文件是否另有规定、各主体是否已经作出决定，均由外部核定。"] },
   jointChoice⟩

/-- 第 31 条第三款“任一主体决定”读法的开放候选模型。

该读法仅作为并列文义候选证明分歧与僵局，不主张已取得有权解释效力。
-/
@[legal_model] def anyReadingModel :
    LegalModel (CoTrusteeCase ExampleDecision → ExampleDecision → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 31, "3"⟩,
                   "共同受托人共同处理信托事务，意见不一致时，按信托文件规定处理；信托文件未规定的，由委托人、受益人或者其利害关系人决定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 31, "2"⟩,
          "共同受托人应当共同处理信托事务，但信托文件规定对某些具体事务由受托人分别处理的，从其规定。"⟩,
          .relatedProvision, "第二款要求共同处理信托事务，但允许信托文件对具体事务分别处理。"⟩]
     conclusion := "任一主体决定读法：只要委托人、受益人或者其利害关系人中的任一方已经作出决定，该决定即进入有效决定集合。"
     scopeNote := "本模型只把任一文义作为开放候选，不主张该读法已取得有权解释效力，也不补造主体之间的优先顺位。"
     externalFacts := ["信托文件是否另有规定、各主体是否已经作出决定，均由外部核定。"] },
   anyEffective⟩

omit [DecidableEq Decision] in
/-- 两个不同决定并存时，“任一主体决定”读法承认两项决定均有效。 -/
theorem any_reading_opposed (c : CoTrusteeCase Decision) (first second : Decision)
    (hfirst : c.settlorChoice = some first)
    (hsecond : c.beneficiaryChoice = some second) (hne : first ≠ second) :
    anyEffective c first ∧ anyEffective c second ∧ first ≠ second := by
  unfold anyEffective effectiveChoices
  simp [hfirst, hsecond, hne]

/-- 同一输入下，“须共同决定”读法因意见不一致而没有决定。 -/
theorem joint_reading_deadlock (c : CoTrusteeCase Decision) (first second : Decision)
    (hfirst : c.settlorChoice = some first)
    (hsecond : c.beneficiaryChoice = some second)
    (hinterested : c.interestedChoice = none) (hne : first ≠ second) :
    jointChoice c = none := by
  unfold jointChoice effectiveChoices
  simp [hfirst, hsecond, hinterested, Ne.symm hne]

/-- 第 31 条第三款的两种文义候选。二者均未被有权解释排除，故标为开放候选。 -/
@[legal_auxiliary "第31条第三款任一文义开放候选，仅用于证明解释分歧"]
def anyCandidate (d : Decision) : Candidate (CoTrusteeCase Decision) where
  id := "trust-art31-any"
  provisionId := "cn_03_016#art31"
  methods := [.literal]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "第 31 条第三款“委托人、受益人或者其利害关系人决定”的任一文义"
      scopeNote := "仅作为尚未被有权解释排除的文义候选，不主张任何主体具有优先决定权。" }
  status := .admissibleOpen
  applies := fun _ => True
  holds := fun c => anyEffective c d

@[legal_auxiliary "第31条第三款共同决定开放候选，仅用于证明解释分歧"]
def jointCandidate (d : Decision) : Candidate (CoTrusteeCase Decision) where
  id := "trust-art31-joint"
  provisionId := "cn_03_016#art31"
  methods := [.literal, .systematic]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "第 31 条第三款“决定”的共同决定文义"
      scopeNote := "仅作为尚未被有权解释排除的共同决定候选，不主张须经全部主体同意。" }
  status := .admissibleOpen
  applies := fun _ => True
  holds := fun c => jointChoice c = some d

/-- 第 31 条第三款没有规定信托文件时，具体案件中的决定主体存在解释分歧。 -/
theorem art31_candidates_not_unique (first second : Decision) (hne : first ≠ second) :
    ∃ c : CoTrusteeCase Decision,
      (anyCandidate (Decision := Decision) first).holds c ∧
        ¬ (jointCandidate (Decision := Decision) first).holds c := by
  refine ⟨⟨some first, some second, none⟩, ?_, ?_⟩
  · unfold anyCandidate anyEffective effectiveChoices
    simp
  · unfold jointCandidate jointChoice effectiveChoices
    simp [Ne.symm hne]

/-- 两种文义读法在同一具体案件上给出相反结论。 -/
theorem readings_disagree (first second : Decision) (hne : first ≠ second) :
    DisagreeOn (fun _ : CoTrusteeCase Decision => True)
      (anyCandidate (Decision := Decision) first).holds
      (jointCandidate (Decision := Decision) first).holds := by
  obtain ⟨c, hany, hjoint⟩ := art31_candidates_not_unique first second hne
  exact ⟨c, trivial, Or.inl ⟨hany, hjoint⟩⟩

/-- 修法/解释对照：信托文件有规定时按信托文件处理是第 31 条第三款的现行明文；
本函数另行模拟“信托文件未规定时以明示并列规则裁决”的候选，不主张该候选已成为现行法。 -/
@[legal_auxiliary "第31条第三款现行明文按信托文件处理；本定义补充的是文件未规定时明示裁决规则的修法/解释对照"]
def jointWithRule (rule : Option Decision) (c : CoTrusteeCase Decision) : Option Decision :=
  match rule with
  | some d => some d
  | none => jointChoice c

/-- 明示裁决规则可以消除共同决定僵局；本定理不表明现行法已经规定文件未规定时的该规则。 -/
theorem rule_resolves (rule : Decision) (c : CoTrusteeCase Decision) :
    jointWithRule (some rule) c = some rule := by
  simp [jointWithRule]

/-- 第 31 条僵局的合成见证。 -/
example :
    anyEffective (Decision := ExampleDecision) ⟨some .first, some .second, none⟩ .first ∧
      jointChoice (Decision := ExampleDecision) ⟨some .first, some .second, none⟩ = none := by
  constructor
  · unfold anyEffective effectiveChoices
    simp
  · exact joint_reading_deadlock _ ExampleDecision.first ExampleDecision.second rfl rfl rfl (by decide)

end CoTrustee

/-! ## 三、第 38、40、49、52 条：辞任、补位与信托存续 -/

section Resignation

/-- 对同意事实的三值记录；`unknown` 不表示拒绝。 -/
@[legal_model, legal_non_action] inductive Consent where
  | granted | refused | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第38条第一款未明列的拒绝事实状态，用于阻断分支"]
  Consent.refused
attribute [legal_auxiliary "同意是否核定尚未查明，不是同意或拒绝"]
  Consent.unknown

@[legal_model] def consentScope : LegalModel (List Consent) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 38, "1"⟩,
                   "设立信托后，经委托人和受益人同意，受托人可以辞任。本法对公益信托的受托人辞任另有规定的，从其规定。"⟩
     methods := [.literal]
     conclusion := "第 38 条第一款以委托人和受益人的“同意”为辞任条件。"
     scopeNote := "拒绝和未核定只是防御性事实状态，不是本款明列的同意词项。" },
   [.granted]⟩

@[legal_model] def consentMapping : LegalModel.EnumerationMapping consentScope :=
  { entries := [("同意", [.granted])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 辞任同意事实。`publicTrust` 为真时，第 38 条把公益信托辞任转致其他规定，
本模型不把其他规定补造成第 38 条第二款的一般规则。 -/
@[legal_model] structure ResignationCase where
  settlorAlive : Bool := true
  settlorConsent : Consent := .unknown
  beneficiaryConsent : Consent := .unknown
  publicTrust : Bool := false

/-- 第 38 条第一款在私人信托下的核验结果。 -/
@[legal_auxiliary "第38条第一款辞任同意判断的派生结果分类，不是独立法定词项"]
inductive ResignationStatus where
  | allowed | blocked | undetermined
  deriving DecidableEq, Repr

/-- 第 38 条第一款：经委托人和受益人同意，受托人可以辞任。

公益信托保留为未定。委托人死亡仅在尚需取得委托人同意且无有效生前同意时阻断；
委托人生前已作出同意时，死亡本身不抹去该同意的效力，仍按受益人同意状态判断。
同意未核定保留为未定，不把缺证当作同意。
-/
@[legal_model] def resignationStatus (c : ResignationCase) : ResignationStatus :=
  if c.publicTrust then .undetermined
  else if !c.settlorAlive then
    match c.settlorConsent, c.beneficiaryConsent with
    | .granted, .granted => .allowed
    | .granted, .refused => .blocked
    | .granted, .unknown => .undetermined
    | _, _ => .blocked
  else
    match c.settlorConsent, c.beneficiaryConsent with
    | .granted, .granted => .allowed
    | .refused, _ => .blocked
    | _, .refused => .blocked
    | _, _ => .undetermined

@[legal_model] def resignationModel : LegalModel (ResignationCase → ResignationStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 38, "1"⟩,
                   "设立信托后，经委托人和受益人同意，受托人可以辞任。本法对公益信托的受托人辞任另有规定的，从其规定。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 38, "2"⟩,
          "受托人辞任的，在新受托人选出前仍应履行管理信托事务的职责。"⟩,
          .relatedProvision, "辞任获准后，在新受托人选出前仍负管理职责；该义务不替代辞任同意。"⟩,
        ⟨⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 52, "1"⟩,
          "信托不因委托人或者受托人的死亡、丧失民事行为能力、依法解散、被依法撤销或者被宣告破产而终止，也不因受托人的辞任而终止。但本法或者信托文件另有规定的除外。"⟩,
          .relatedProvision, "信托不因委托人死亡或受托人辞任而终止，故辞任同意受阻时信托关系仍然存续。"⟩]
     conclusion := "私人信托的受托人辞任须同时取得委托人与受益人同意；委托人死亡时，第 38 条本身没有规定同意代行或替代机制，仅在尚需取得委托人同意且无有效生前同意时阻断，生前的有效同意不因死亡而失效。"
     scopeNote := "仅核验第 38 条第一款的私人信托辞任同意；公益信托及其他法律的特别规定不在本模型内。"
     externalFacts := ["委托人是否生存、双方是否已经（包括生前）作出有效同意，以及是否属于公益信托，均由外部核定。"] },
   resignationStatus⟩

/-- 委托人死亡且其同意仍未核定（尚需取得同意、无有效生前同意）时，
第 38 条第一款不产生辞任许可。委托人已生前的同意不在此阻断范围内。 -/
theorem settlor_death_blocks (c : ResignationCase)
    (hpublic : c.publicTrust = false) (hdead : c.settlorAlive = false)
    (hunknown : c.settlorConsent = .unknown) :
    resignationStatus c = .blocked := by
  simp [resignationStatus, hpublic, hdead, hunknown]

/-- 委托人生前已同意、受益人也已同意时，委托人死亡不抹去同意的效力。 -/
theorem settlor_death_prior_consent_allows (c : ResignationCase)
    (hpublic : c.publicTrust = false) (hdead : c.settlorAlive = false)
    (hs : c.settlorConsent = .granted) (hb : c.beneficiaryConsent = .granted) :
    resignationStatus c = .allowed := by
  simp [resignationStatus, hpublic, hdead, hs, hb]

/-- 委托人生前已同意而受益人同意尚未核定时，死亡不转为阻断，结果仍为未定。 -/
theorem settlor_death_prior_consent_pending_undetermined (c : ResignationCase)
    (hpublic : c.publicTrust = false) (hdead : c.settlorAlive = false)
    (hs : c.settlorConsent = .granted) (hb : c.beneficiaryConsent = .unknown) :
    resignationStatus c = .undetermined := by
  simp [resignationStatus, hpublic, hdead, hs, hb]

/-- 私人信托委托人在世时，辞任同意三态的完整充要刻画。 -/
theorem resignationStatus_alive_iff (c : ResignationCase)
    (hpublic : c.publicTrust = false) (halive : c.settlorAlive = true) :
    (resignationStatus c = .allowed ↔
      c.settlorConsent = .granted ∧ c.beneficiaryConsent = .granted) ∧
    (resignationStatus c = .blocked ↔
      c.settlorConsent = .refused ∨ c.beneficiaryConsent = .refused) ∧
    (resignationStatus c = .undetermined ↔
      c.settlorConsent ≠ .refused ∧ c.beneficiaryConsent ≠ .refused ∧
        (c.settlorConsent = .unknown ∨ c.beneficiaryConsent = .unknown)) := by
  cases hs : c.settlorConsent <;> cases hb : c.beneficiaryConsent <;>
    simp [resignationStatus, hpublic, halive, hs, hb] <;> decide

/-- 私人信托委托人死亡时，辞任同意三态的完整充要刻画：
生前已同意时不因死亡阻断，死亡阻断限于委托人同意尚未核定或已拒绝。 -/
theorem resignationStatus_dead_iff (c : ResignationCase)
    (hpublic : c.publicTrust = false) (hdead : c.settlorAlive = false) :
    (resignationStatus c = .allowed ↔
      c.settlorConsent = .granted ∧ c.beneficiaryConsent = .granted) ∧
    (resignationStatus c = .blocked ↔
      c.settlorConsent ≠ .granted ∨ c.beneficiaryConsent = .refused) ∧
    (resignationStatus c = .undetermined ↔
      c.settlorConsent = .granted ∧ c.beneficiaryConsent = .unknown) := by
  cases hs : c.settlorConsent <;> cases hb : c.beneficiaryConsent <;>
    simp [resignationStatus, hpublic, hdead, hs, hb] <;> decide

/-- 委托人与受益人均未拒绝且至少一方同意尚未核定时，结果全域锁定为未定。 -/
theorem no_refusal_unknown_undetermined (c : ResignationCase)
    (hpublic : c.publicTrust = false) (halive : c.settlorAlive = true)
    (hs : c.settlorConsent ≠ .refused) (hb : c.beneficiaryConsent ≠ .refused)
    (hunknown : c.settlorConsent = .unknown ∨ c.beneficiaryConsent = .unknown) :
    resignationStatus c = .undetermined := by
  rcases hunknown with hu | hu
  · cases hbc : c.beneficiaryConsent with
    | refused => exact False.elim (hb hbc)
    | granted => simp [resignationStatus, hpublic, halive, hu, hbc]
    | unknown => simp [resignationStatus, hpublic, halive, hu, hbc]
  · cases hsc : c.settlorConsent with
    | refused => exact False.elim (hs hsc)
    | granted => simp [resignationStatus, hpublic, halive, hsc, hu]
    | unknown => simp [resignationStatus, hpublic, halive, hsc, hu]

/-- 委托人与受益人均已同意时，第 38 条第一款允许辞任。 -/
theorem both_consents_allow (c : ResignationCase)
    (hpublic : c.publicTrust = false) (halive : c.settlorAlive = true)
    (hs : c.settlorConsent = .granted) (hb : c.beneficiaryConsent = .granted) :
    resignationStatus c = .allowed := by
  simp [resignationStatus, hpublic, halive, hs, hb]

/-- 任一方拒绝同意时，辞任被阻断。 -/
theorem refusal_blocks (c : ResignationCase)
    (hpublic : c.publicTrust = false) (halive : c.settlorAlive = true)
    (h : c.settlorConsent = .refused ∨ c.beneficiaryConsent = .refused) :
    resignationStatus c = .blocked := by
  rcases h with h | h
  · cases hb : c.beneficiaryConsent <;> simp [resignationStatus, hpublic, halive, h, hb]
  · cases hs : c.settlorConsent <;> simp [resignationStatus, hpublic, halive, h, hs]

/-- 同意尚未核定时，不能确认辞任已经获准；受益人拒绝同意的分支除外。 -/
theorem unknown_consent_undetermined (c : ResignationCase)
    (hpublic : c.publicTrust = false) (halive : c.settlorAlive = true)
    (hs : c.settlorConsent = .unknown)
    (hb : c.beneficiaryConsent ≠ .refused) :
    resignationStatus c = .undetermined := by
  cases hbc : c.beneficiaryConsent with
  | granted => simp [resignationStatus, hpublic, halive, hs, hbc]
  | unknown => simp [resignationStatus, hpublic, halive, hs, hbc]
  | refused => exact False.elim (hb hbc)

/-- 第 38 条第二款的过渡期事实：辞任是否已经获准，以及新受托人是否已经选出。 -/
@[legal_model] structure ResignationDutyCase where
  resignation : ResignationCase
  newTrusteeSelected : Bool := false

/-- 第 38 条第二款：受托人辞任获准后，在新受托人选出前仍应履行管理信托事务的职责。 -/
@[legal_model] def dutyContinuesBeforeSuccessor (c : ResignationDutyCase) : Bool :=
  if resignationStatus c.resignation = .allowed then !c.newTrusteeSelected else false

@[legal_model] def resignationDutyModel : LegalModel (ResignationDutyCase → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 38, "2"⟩,
                   "受托人辞任的，在新受托人选出前仍应履行管理信托事务的职责。"⟩
     methods := [.literal]
     conclusion := "受托人辞任获准后，在新受托人选出前仍应履行管理信托事务的职责。"
     scopeNote := "仅核验第 38 条第二款辞任获准后的过渡期职责；辞任是否获准、新受托人是否选出均由外部核定。"
     externalFacts := ["辞任是否已经依第 38 条第一款获准，以及新受托人是否已经选出。"] },
   dutyContinuesBeforeSuccessor⟩

/-- 第 38 条第二款：辞任获准且新受托人尚未选出时，管理职责继续存在。 -/
theorem duty_continues_before_successor (c : ResignationCase)
    (h : resignationStatus c = .allowed) :
    dutyContinuesBeforeSuccessor ⟨c, false⟩ = true := by
  simp [dutyContinuesBeforeSuccessor, h]

/-- 第 38 条第二款：新受托人选出后，过渡期管理职责不再由辞任受托人承担。 -/
theorem duty_ends_after_successor (c : ResignationCase)
    (h : resignationStatus c = .allowed) :
    dutyContinuesBeforeSuccessor ⟨c, true⟩ = false := by
  simp [dutyContinuesBeforeSuccessor, h]

/-- 第 38 条第二款：辞任未获准时，不适用本款的过渡期职责规则。 -/
theorem no_duty_without_resignation (c : ResignationCase) (selected : Bool)
    (h : resignationStatus c ≠ .allowed) :
    dutyContinuesBeforeSuccessor ⟨c, selected⟩ = false := by
  simp [dutyContinuesBeforeSuccessor, h]

/-- 第 52 条列举的十一类不因之终止信托的事件：委托人或者受托人的死亡、
丧失民事行为能力、依法解散、被依法撤销或者被宣告破产，以及受托人的辞任。
事件类型由外部事实核定。 -/
@[legal_model, legal_non_action] inductive Article52Event where
  | settlorDeath
  | trusteeDeath
  | settlorLossOfCapacity
  | trusteeLossOfCapacity
  | settlorDissolution
  | trusteeDissolution
  | settlorRevocation
  | trusteeRevocation
  | settlorBankruptcy
  | trusteeBankruptcy
  | trusteeResignation
  deriving DecidableEq, Repr

/-- 第 52 条存续事实：发生的事件或者不属于本条列举事件，并核定是否存在
本法或信托文件另有规定的相反安排。 -/
@[legal_model] structure TrustContinuityFacts where
  listedEvent : Option Article52Event
  contraryProvision : Bool := false
  deriving DecidableEq, Repr

/-- 第 52 条的三类判定结果：受本条保护、相反规定排除本条保护、或者事件不在本条列举范围。 -/
@[legal_auxiliary "第52条三态判定结果分类，不是独立法定词项"]
inductive TrustContinuityStatus where
  | protectedByArticle52
  | contraryProvisionExcludesProtection
  | outsideArticle52
  deriving DecidableEq, Repr

@[legal_model] def article52EventScope : LegalModel (List Article52Event) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 52, "1"⟩,
                   "信托不因委托人或者受托人的死亡、丧失民事行为能力、依法解散、被依法撤销或者被宣告破产而终止，也不因受托人的辞任而终止。但本法或者信托文件另有规定的除外。"⟩
     methods := [.literal]
     conclusion := "第 52 条列举委托人或者受托人的死亡、丧失民事行为能力、依法解散、被依法撤销或者被宣告破产，以及受托人的辞任，共十一类不因之终止信托的事件。"
     scopeNote := "仅列本条列举事件；相反规定另由 `contraryProvision` 核定，不把其他终止事由并入本条保护范围。" },
   [.settlorDeath, .trusteeDeath, .settlorLossOfCapacity, .trusteeLossOfCapacity,
    .settlorDissolution, .trusteeDissolution, .settlorRevocation, .trusteeRevocation,
    .settlorBankruptcy, .trusteeBankruptcy, .trusteeResignation]⟩

@[legal_model] def article52EventMapping : LegalModel.EnumerationMapping article52EventScope :=
  { entries := [("委托人死亡", [.settlorDeath]), ("受托人死亡", [.trusteeDeath]),
      ("委托人丧失民事行为能力", [.settlorLossOfCapacity]),
      ("受托人丧失民事行为能力", [.trusteeLossOfCapacity]),
      ("委托人依法解散", [.settlorDissolution]), ("受托人依法解散", [.trusteeDissolution]),
      ("委托人被依法撤销", [.settlorRevocation]), ("受托人被依法撤销", [.trusteeRevocation]),
      ("委托人被宣告破产", [.settlorBankruptcy]), ("受托人被宣告破产", [.trusteeBankruptcy]),
      ("受托人辞任", [.trusteeResignation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 52 条：发生所列事件且无本法或信托文件相反规定时，信托继续存在；
相反规定仅排除本条保护，是否实际终止由该相反规定另行核定。 -/
@[legal_model] def trustContinuity (f : TrustContinuityFacts) : TrustContinuityStatus :=
  match f.listedEvent with
  | none => .outsideArticle52
  | some _ =>
      if f.contraryProvision then .contraryProvisionExcludesProtection
      else .protectedByArticle52

@[legal_model] def trustContinuityModel : LegalModel (TrustContinuityFacts → TrustContinuityStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 52, "1"⟩,
                   "信托不因委托人或者受托人的死亡、丧失民事行为能力、依法解散、被依法撤销或者被宣告破产而终止，也不因受托人的辞任而终止。但本法或者信托文件另有规定的除外。"⟩
     methods := [.literal]
     conclusion := "发生第 52 条列举事件且无相反规定时，信托受本条保护而继续存在；相反规定仅排除本条保护，事件本身是否导致终止由该相反规定另行核定；不在列举范围的事件不适用本条。"
     scopeNote := "仅核验第 52 条列举事件、相反规定与不属列举事件三种状态，不判断相反规定是否实际终止信托。"
     externalFacts := ["发生的事件是否属于第 52 条所列十一类事件，以及是否存在本法或信托文件规定的相反安排。"] },
   trustContinuity⟩

/-- 第 52 条全称定理：无论发生十一类列举事件中的哪一类，没有相反规定时信托受本条保护。 -/
theorem trust_listed_event_protected (e : Article52Event) :
    trustContinuity ⟨some e, false⟩ = .protectedByArticle52 := by
  rfl

/-- 第 52 条：本法或信托文件另有规定时，本条不提供存续保护。 -/
theorem trust_listed_event_contrary_provision (e : Article52Event) :
    trustContinuity ⟨some e, true⟩ = .contraryProvisionExcludesProtection := by
  rfl

/-- 第 52 条：不在本条列举范围的事件不适用本条的存续保护。 -/
theorem trust_unlisted_event_outside (contraryProvision : Bool) :
    trustContinuity ⟨none, contraryProvision⟩ = .outsideArticle52 := by
  cases contraryProvision <;> rfl

/-- 因辞任而终止职责，以第 38 条辞任获准为前提。 -/
@[legal_auxiliary "第38条辞任获准与第40条职责终止之间的计算辅助"]
def dutiesTerminatedByResignation (c : ResignationCase) : Bool :=
  resignationStatus c = .allowed

/-- 第 38 条与第 40 条的衔接：辞任未获准时，不能以辞任为由启动新受托人选任。 -/
theorem no_successor_by_blocked_resignation (c : ResignationCase)
    (h : resignationStatus c = .blocked) :
    dutiesTerminatedByResignation c = false := by
  simp [dutiesTerminatedByResignation, h]

/-- 第 40 条第一款：职责终止后，信托文件、委托人、受益人、监护人依次选任。 -/
@[legal_model, legal_non_action] inductive SuccessorRoute where
  | document | settlor | beneficiary | guardian | none
  deriving DecidableEq, Repr

attribute [legal_auxiliary "四条路径均不能确定时的派生结果，不是第40条第一款明列路径"]
  SuccessorRoute.none

@[legal_model] def successorScope : LegalModel (List SuccessorRoute) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 40, "1"⟩,
                   "受托人职责终止的，依照信托文件规定选任新受托人；信托文件未规定的，由委托人选任；委托人不指定或者无能力指定的，由受益人选任；受益人为无民事行为能力人或者限制民事行为能力人的，依法由其监护人代行选任。"⟩
     methods := [.literal]
     conclusion := "第 40 条第一款列出信托文件、委托人、受益人、监护人四条选任路径。"
     scopeNote := "none 只是四路径均不能确定时的派生结果，不是本款明列路径。" },
   [.document, .settlor, .beneficiary, .guardian]⟩

@[legal_model] def successorMapping : LegalModel.EnumerationMapping successorScope :=
  { entries := [("信托文件", [.document]), ("委托人", [.settlor]),
      ("受益人", [.beneficiary]), ("监护人", [.guardian])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 40 条第一款的选任顺位；前一路径不能确定时才进入下一顺位。
`settlorCan` 表示委托人有无指定能力，`settlorAppoints` 表示其是否实际作出指定；
二者任一不成立（有能力却未指定，或无能力指定）均转由受益人顺位选任。
`beneficiaryFullCapacity = false` 表示受益人为无民事行为能力人或者限制民事行为能力人，
只有该情形才进入监护人代行选任；完全民事行为能力受益人未完成选任时不落入监护人兜底。 -/
@[legal_model] def successorRoute (document : Bool) (settlorCan : Bool)
    (settlorAppoints : Bool) (beneficiaryCan : Bool) (beneficiaryFullCapacity : Bool)
    (guardianCan : Bool) : SuccessorRoute :=
  if document then .document
  else if settlorCan && settlorAppoints then .settlor
  else if beneficiaryFullCapacity then
    if beneficiaryCan then .beneficiary else .none
  else if guardianCan then .guardian
  else .none

@[legal_model] def successorModel :
    LegalModel (Bool → Bool → Bool → Bool → Bool → Bool → SuccessorRoute) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 40, "1"⟩,
                   "受托人职责终止的，依照信托文件规定选任新受托人；信托文件未规定的，由委托人选任；委托人不指定或者无能力指定的，由受益人选任；受益人为无民事行为能力人或者限制民事行为能力人的，依法由其监护人代行选任。"⟩
     methods := [.literal, .systematic]
     conclusion := "第 40 条按信托文件、委托人、受益人的顺序选任；委托人不指定（有能力却未实际指定）或者无能力指定的，均转由受益人选任；仅在受益人为无民事行为能力人或者限制民事行为能力人时，才依法由其监护人代行选任。"
     scopeNote := "仅核验第 40 条第一款的选任顺位；不判断职责终止是否已经依法发生，也不把监护人作为完全民事行为能力受益人的一般兜底。"
     assumptions := ["受益人民事行为能力状况与各主体能否、是否实际选任分别由外部核定；beneficiaryFullCapacity=false 表示无或限制民事行为能力。"]
     externalFacts := ["信托文件是否另有规定，委托人能否指定、是否实际指定，受益人、监护人是否能够选任，以及受益人是否具有完全民事行为能力。"] },
   successorRoute⟩

/-- 第 40 条顺位：信托文件有规定时优先。 -/
theorem successor_document (settlorCan settlorAppoints beneficiaryCan beneficiaryFullCapacity guardianCan : Bool) :
    successorRoute true settlorCan settlorAppoints beneficiaryCan beneficiaryFullCapacity guardianCan = .document := by
  simp [successorRoute]

/-- 第 40 条顺位：无信托文件规定且委托人有能力并实际指定时，由委托人选任。 -/
theorem successor_settlor (beneficiaryCan beneficiaryFullCapacity guardianCan : Bool) :
    successorRoute false true true beneficiaryCan beneficiaryFullCapacity guardianCan = .settlor := by
  simp [successorRoute]

/-- 第 40 条转交路径一：委托人有能力却未实际指定，受益人完全民事行为能力且可指定时，
由受益人选任。 -/
theorem successor_settlor_nondesignation (guardianCan : Bool) :
    successorRoute false true false true true guardianCan = .beneficiary := by
  simp [successorRoute]

/-- 第 40 条转交路径二：委托人无能力指定（无论是否愿意），受益人完全民事行为能力且可指定时，
由受益人选任。 -/
theorem successor_settlor_incapacity (settlorAppoints guardianCan : Bool) :
    successorRoute false false settlorAppoints true true guardianCan = .beneficiary := by
  cases settlorAppoints <;> simp [successorRoute]

/-- 第 40 条顺位：委托人未完成有效指定（不能或未实际指定），受益人具有完全民事行为能力
且可指定时，由受益人选任。 -/
theorem successor_beneficiary (settlorCan settlorAppoints guardianCan : Bool)
    (hsettlor : (settlorCan && settlorAppoints) = false) :
    successorRoute false settlorCan settlorAppoints true true guardianCan = .beneficiary := by
  simp [successorRoute, hsettlor]

/-- 第 40 条顺位：委托人未完成有效指定、受益人为无/限制民事行为能力人且监护人能够选任时，
才由监护人代行选任；`beneficiaryCan` 为该分支下不参与决定的事实。 -/
theorem successor_guardian (settlorCan settlorAppoints beneficiaryCan : Bool)
    (hsettlor : (settlorCan && settlorAppoints) = false) :
    successorRoute false settlorCan settlorAppoints beneficiaryCan false true = .guardian := by
  simp [successorRoute, hsettlor]

/-- 第 40 条边界：委托人未完成有效指定且完全民事行为能力受益人未完成选任时，
不得由监护人作为兜底。 -/
theorem successor_full_capacity_no_guardian (settlorCan settlorAppoints guardianCan : Bool)
    (hsettlor : (settlorCan && settlorAppoints) = false) :
    successorRoute false settlorCan settlorAppoints false true guardianCan = .none := by
  simp [successorRoute, hsettlor]

/-- 第 40 条边界：委托人未完成有效指定、受益人为无/限制民事行为能力人但监护人不能选任时，
不产生新受托人；`beneficiaryCan` 为该分支下不参与决定的事实。 -/
theorem successor_incapacitated_no_guardian (settlorCan settlorAppoints beneficiaryCan : Bool)
    (hsettlor : (settlorCan && settlorAppoints) = false) :
    successorRoute false settlorCan settlorAppoints beneficiaryCan false false = .none := by
  simp [successorRoute, hsettlor]

/-- 第 40 条第一款选任顺位的完整充要刻画：五类结果各自当且仅当对应条件成立。 -/
theorem successorRoute_iff (document settlorCan settlorAppoints beneficiaryCan
    beneficiaryFullCapacity guardianCan : Bool) :
    (successorRoute document settlorCan settlorAppoints beneficiaryCan beneficiaryFullCapacity guardianCan = .document ↔
      document = true) ∧
    (successorRoute document settlorCan settlorAppoints beneficiaryCan beneficiaryFullCapacity guardianCan = .settlor ↔
      document = false ∧ settlorCan = true ∧ settlorAppoints = true) ∧
    (successorRoute document settlorCan settlorAppoints beneficiaryCan beneficiaryFullCapacity guardianCan = .beneficiary ↔
      document = false ∧ (settlorCan && settlorAppoints) = false ∧
        beneficiaryFullCapacity = true ∧ beneficiaryCan = true) ∧
    (successorRoute document settlorCan settlorAppoints beneficiaryCan beneficiaryFullCapacity guardianCan = .guardian ↔
      document = false ∧ (settlorCan && settlorAppoints) = false ∧
        beneficiaryFullCapacity = false ∧ guardianCan = true) ∧
    (successorRoute document settlorCan settlorAppoints beneficiaryCan beneficiaryFullCapacity guardianCan = .none ↔
      document = false ∧ (settlorCan && settlorAppoints) = false ∧
        ((beneficiaryFullCapacity = true ∧ beneficiaryCan = false) ∨
          (beneficiaryFullCapacity = false ∧ guardianCan = false))) := by
  cases document <;> cases settlorCan <;> cases settlorAppoints <;>
    cases beneficiaryCan <;> cases beneficiaryFullCapacity <;> cases guardianCan <;>
    simp [successorRoute] <;> decide

/-- 第 40 条反例复验：无信托文件规定、委托人有能力但明确不指定、受益人完全民事行为能力
且可指定时，不得停在委托人路径，应转由受益人选任。 -/
example :
    successorRoute false true false true true false = .beneficiary := by
  simp [successorRoute]

/-- 第 40 条反例复验：无信托文件规定、委托人无能力指定（即使愿意）、受益人完全民事行为能力
且可指定时，也转由受益人选任。 -/
example :
    successorRoute false false true true true false = .beneficiary := by
  simp [successorRoute]

/-- 第 49 条第一款的受益人诉讼路径仅及于第 20 至 23 条权利。 -/
@[legal_model, legal_non_action] inductive BeneficiaryRight where
  | inspect | adjust | revoke | dismiss | resignationConsent
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第38条辞任同意不在第49条第一款列举的第二十条至第二十三条权利范围内，用作范围外对照"]
  BeneficiaryRight.resignationConsent

@[legal_model] def beneficiaryRightScope : LegalModel (List BeneficiaryRight) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 49, "1"⟩,
                   "受益人可以行使本法第二十条至第二十三条规定的委托人享有的权利。受益人行使上述权利，与委托人意见不一致时，可以申请人民法院作出裁定。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 20, "1"⟩,
         "委托人有权了解其信托财产的管理运用、处分及收支情况，并有权要求受托人作出说明。"⟩,
         .relatedProvision, "第 20 条规定的了解、说明请求权。"⟩,
       ⟨⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 21, "1"⟩,
         "因设立信托时未能预见的特别事由，致使信托财产的管理方法不利于实现信托目的或者不符合受益人的利益时，委托人有权要求受托人调整该信托财产的管理方法。"⟩,
         .relatedProvision, "第 21 条规定的调整管理方法请求权。"⟩,
       ⟨⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 22, "1"⟩,
         "受托人违反信托目的处分信托财产或者因违背管理职责、处理信托事务不当致使信托财产受到损失的，委托人有权申请人民法院撤销该处分行为，并有权要求受托人恢复信托财产的原状或者予以赔偿；该信托财产的受让人明知是违反信托目的而接受该财产的，应当予以返还或者予以赔偿。"⟩,
         .relatedProvision, "第 22 条规定的撤销处分行为等请求权。"⟩,
       ⟨⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 23, "1"⟩,
         "受托人违反信托目的处分信托财产或者管理运用、处分信托财产有重大过失的，委托人有权依照信托文件的规定解任受托人，或者申请人民法院解任受托人。"⟩,
         .relatedProvision, "第 23 条规定的解任受托人请求权。"⟩]
     conclusion := "第 49 条第一款把受益人可行使的委托人权利限定为第二十条至第二十三条；辞任同意不在其中。"
     scopeNote := "只区分权利是否落入第 20 至 23 条范围，不展开各条权利的实体要件。" },
   [.inspect, .adjust, .revoke, .dismiss]⟩

@[legal_model] def beneficiaryRightMapping : LegalModel.EnumerationMapping beneficiaryRightScope :=
  { entries := [("了解", [.inspect]), ("调整", [.adjust]),
      ("撤销", [.revoke]), ("解任", [.dismiss])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 49 条第一款：权利属于第 20 至 23 条且与委托人意见不一致时，可申请法院裁定。 -/
@[legal_model] def courtRoute (r : BeneficiaryRight) (disagreement : Bool) : Bool :=
  match r with
  | .resignationConsent => false
  | _ => disagreement

@[legal_model] def courtRouteModel : LegalModel (BeneficiaryRight → Bool → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", ArticleId.ordinary 49, "1"⟩,
                   "受益人可以行使本法第二十条至第二十三条规定的委托人享有的权利。受益人行使上述权利，与委托人意见不一致时，可以申请人民法院作出裁定。"⟩
     methods := [.literal]
     conclusion := "受益人可申请法院裁定的路径限于第二十条至第二十三条权利，并以与委托人意见不一致为条件；辞任同意不在该范围内。"
     scopeNote := "仅核验第 49 条第一款的诉讼路径范围与分歧条件，不判断受益人对其他事项是否另有救济。"
     externalFacts := ["具体争议是否落入第二十条至第二十三条的权利类型，以及受益人与委托人是否意见不一致，均由外部核定。"] },
   courtRoute⟩

/-- 第 49 条可申请法院裁定的路径，当且仅当权利属于第 20 至 23 条且与委托人意见不一致。 -/
theorem courtRoute_covered_iff (r : BeneficiaryRight) (disagreement : Bool) :
    courtRoute r disagreement = true ↔ r ≠ .resignationConsent ∧ disagreement = true := by
  cases r <;> cases disagreement <;> simp [courtRoute]

/-- 第 49 条没有把第 38 条的辞任同意纳入受益人可申请法院裁定的权利范围。 -/
theorem art49_not_resignation_consent (disagreement : Bool) :
    courtRoute .resignationConsent disagreement = false := by
  rfl

/-- 修法/解释候选：委托人死亡时以受益人同意加法院/有权机关批准代行同意。 -/
@[legal_auxiliary "第38条修法/解释批准对照，不是现行法明文"]
def resignationWithApproval (courtApproved : Bool) (c : ResignationCase) : ResignationStatus :=
  if c.publicTrust then .undetermined
  else if !c.settlorAlive && courtApproved && c.beneficiaryConsent = .granted then
    .allowed
  else resignationStatus c

/-- 法院/有权机关批准可以消除委托人死亡造成的同意主体缺位；该规则并非现行法明文。 -/
theorem approval_resolves_death (c : ResignationCase)
    (hpublic : c.publicTrust = false) (hdead : c.settlorAlive = false)
    (hbeneficiary : c.beneficiaryConsent = .granted) :
    resignationWithApproval true c = .allowed := by
  simp [resignationWithApproval, hpublic, hdead, hbeneficiary]

/-- 第 38 条合成见证：委托人死亡、受益人同意，现行规则仍阻断辞任。 -/
example :
    resignationStatus ⟨false, .unknown, .granted, false⟩ = .blocked := by
  simp [resignationStatus]

/-- 第 38、40 条合成见证：同一事实下，第 40 条不能先行启动补位。 -/
example :
    resignationStatus ⟨false, .unknown, .granted, false⟩ ≠ .allowed := by
  simp [resignationStatus]

end Resignation

end CnLaw.Semantics.TrusteeDeadlock

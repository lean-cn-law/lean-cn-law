import Std
import CnLaw.Kernel.Interpretation

/-!
# PropertyPrepayment

最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释
第3条，法释〔2020〕17号修正，2021-01-01施行。

Source:
https://www.court.gov.cn/zixun/xiangqing/282621.html

Associated Civil Code provisions: Articles 944, 948, 949, 950.
https://ipc.court.gov.cn/zh-cn/news/view-371.html

S1: termination, owner request and actual advance payment.
S2: service-period partition, actual performance and the
distinction between unlawful retention and lawful transition.

Amounts are externally established integer fen.
No daily rate or duration-based monetary allocation is inferred.

None denotes unresolved evidence or invalid settlement input.
Some 0 denotes no positive refund under the selected rule,
not a comprehensive rejection of all possible legal remedies.
-/

namespace CnLaw.Semantics.PropertyPrepayment

/-- Relative position of a nonempty half-open interval. -/
inductive Phase where
  | before
  | after
  deriving DecidableEq, Repr

/--
Effective termination and the owner's refund request are
externally established facts, not inferred from expiry alone.
-/
structure Context where
  ended : Option Bool
  ownerClaim : Option Bool
  terminationDay : Option Nat
  deriving DecidableEq, Repr

/--
Each segment has externally established advance-payment allocation.

bar949:
  Whether Article 949 bars post-termination fees.

eligible950:
  Preliminary Article 950 fee eligibility supplied by the
  corresponding model or legal fact-finder, before applying
  the Article 949 bar.

Neither field is inferred from continued physical occupation.
-/
structure Segment where
  startDay : Nat
  endDay : Nat
  advanceFen : Option Nat
  provided : Option Bool
  bar949 : Option Bool
  eligible950 : Option Bool
  deriving DecidableEq, Repr

/--
Intervals use [startDay, endDay).

A segment crossing termination must be split.
Empty and reversed intervals are invalid.
-/
def classify (s e t : Nat) : Option Phase :=
  if s < e then
    if e ≤ t then some .before
    else if t ≤ s then some .after
    else none
  else none

/-- Evidence gate; missing evidence is not established falsity. -/
def gate (fact : Option Bool) (result : Option Nat) :
    Option Nat :=
  match fact with
  | some true => result
  | some false => some 0
  | none => none

abbrev SegmentRule := Phase → Segment → Option Nat

/--
Common evidential and accounting interface.

A confirmed zero advance cannot generate a refund.
Otherwise, the relevant interval must be established.
-/
def run (c : Context) (s : Segment)
    (rule : SegmentRule) : Option Nat :=
  gate c.ended
    (gate c.ownerClaim
      (if s.advanceFen = some 0 then some 0
       else
         match c.terminationDay with
         | none => none
         | some t =>
           match classify s.startDay s.endDay t with
           | none => none
           | some p => rule p s))

/--
Literal Article 3 rule.

The factual question is whether service was provided for
the allocated period, not whether an individual owner
personally used the service.
-/
def literalSlice : SegmentRule :=
  fun _ s =>
    match s.provided with
    | some true => some 0
    | some false => s.advanceFen
    | none => none

def literalRefund (c : Context) (s : Segment) :
    Option Nat :=
  run c s literalSlice

/--
Systematic candidate interpretation:

If Article 949 independently establishes a post-termination
fee bar, advance payment should not defeat that protection.

This is an open interpretive candidate, not an assertion
that Article 949 expressly provides a refund cause of action.
-/
def integratedSlice : SegmentRule :=
  fun p s =>
    match p with
    | .before => literalSlice .before s
    | .after =>
      match s.bar949 with
      | some true => s.advanceFen
      | some false => literalSlice .after s
      | none =>
        match s.provided with
        | some false => s.advanceFen
        | _ => none

def integratedRefund (c : Context) (s : Segment) :
    Option Nat :=
  run c s integratedSlice

/--
Alternative prospective interpretation:

Article 3 directly settles the post-termination period.
An unserved pre-termination segment is reserved for review,
rather than automatically rejected or awarded.
-/
def prospectiveSlice : SegmentRule :=
  fun p s =>
    match p with
    | .after => literalSlice .after s
    | .before =>
      match s.provided with
      | some true => some 0
      | _ => none

def prospectiveRefund (c : Context) (s : Segment) :
    Option Nat :=
  run c s prospectiveSlice

/--
Interface-level consistency check only.

Article 949's confirmed prohibition prevails over preliminary
Article 950 eligibility. No Article 950 eligibility test is
reimplemented here.
-/
def netTransitionEligibility
    (bar eligible : Option Bool) : Option Bool :=
  match bar, eligible with
  | some true, _ => some false
  | some false, e => e
  | none, some false => some false
  | none, _ => none

/-- Missing settlement amounts propagate to the total. -/
def combine (a b : Option Nat) : Option Nat :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

/--
Two adjacent segments may be settled together only if their
allocated advances reconcile with the externally established
total.

No overlap, empty segment, gap or invented rate is accepted.
This is an accounting interface, not a new statutory condition.
-/
def splitRefund (c : Context) (a b : Segment)
    (totalFen : Nat) (rule : SegmentRule) : Option Nat :=
  if a.startDay < a.endDay ∧
     a.endDay = b.startDay ∧
     b.startDay < b.endDay then
    match a.advanceFen, b.advanceFen with
    | some x, some y =>
      if x + y = totalFen then
        combine (run c a rule) (run c b rule)
      else none
    | _, _ => none
  else none

/-! ## Universal interval-boundary theorems -/

theorem phase_before (s e t : Nat)
    (hne : s < e) (h : e ≤ t) :
    classify s e t = some .before := by
  simp [classify, hne, h]

theorem phase_after (s e t : Nat)
    (hne : s < e) (h : t ≤ s) :
    classify s e t = some .after := by
  have hn : ¬ e ≤ t :=
    Nat.not_le_of_lt (Nat.lt_of_le_of_lt h hne)
  simp [classify, hne, hn, h]

theorem phase_crossing (s e t : Nat)
    (h1 : s < t) (h2 : t < e) :
    classify s e t = none := by
  have hne : s < e := Nat.lt_trans h1 h2
  simp [classify, hne,
    Nat.not_le_of_lt h2, Nat.not_le_of_lt h1]

theorem phase_invalid (s e t : Nat)
    (h : e ≤ s) :
    classify s e t = none := by
  simp [classify, Nat.not_lt_of_ge h]

/-! ## S1: termination, request and payment evidence -/

theorem art3_not_terminated
    (c : Context) (s : Segment)
    (h : c.ended = some false) :
    literalRefund c s = some 0 := by
  simp [literalRefund, run, gate, h]

theorem art3_missing_termination
    (c : Context) (s : Segment)
    (h : c.ended = none) :
    literalRefund c s = none := by
  simp [literalRefund, run, gate, h]

theorem art3_no_owner_claim
    (c : Context) (s : Segment)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some false) :
    literalRefund c s = some 0 := by
  simp [literalRefund, run, gate, he, hq]

theorem art3_missing_owner_claim
    (c : Context) (s : Segment)
    (he : c.ended = some true)
    (hq : c.ownerClaim = none) :
    literalRefund c s = none := by
  simp [literalRefund, run, gate, he, hq]

theorem art3_no_advance
    (c : Context) (s : Segment)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ha : s.advanceFen = some 0) :
    literalRefund c s = some 0 := by
  simp [literalRefund, run, gate, he, hq, ha]

/--
Reusable evaluation lemma: positive allocated payment,
established context and established segment.
-/
theorem run_known
    (c : Context) (s : Segment)
    (rule : SegmentRule) (t : Nat) (p : Phase)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some p)
    (ha : s.advanceFen ≠ some 0) :
    run c s rule = rule p s := by
  simp [run, gate, he, hq, ht, hp, ha]

/--
Representative Article 3 theorem.

For every positive amount of established advance payment,
termination plus an owner's refund claim and established
non-performance yields exactly the allocated advance.
-/
theorem art3_unserved_refund
    (c : Context) (s : Segment)
    (t n : Nat) (p : Phase)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some p)
    (hs : s.provided = some false)
    (ha : s.advanceFen = some (Nat.succ n)) :
    literalRefund c s = some (Nat.succ n) := by
  simp [literalRefund, run, gate, literalSlice,
    he, hq, ht, hp, hs, ha]

theorem art3_missing_advance
    (c : Context) (s : Segment)
    (t : Nat) (p : Phase)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some p)
    (hs : s.provided = some false)
    (ha : s.advanceFen = none) :
    literalRefund c s = none := by
  simp [literalRefund, run, gate, literalSlice,
    he, hq, ht, hp, hs, ha]

theorem art3_missing_service
    (c : Context) (s : Segment)
    (t n : Nat) (p : Phase)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some p)
    (ha : s.advanceFen = some (Nat.succ n))
    (hs : s.provided = none) :
    literalRefund c s = none := by
  simp [literalRefund, run, gate, literalSlice,
    he, hq, ht, hp, ha, hs]

theorem art3_missing_termination_day
    (c : Context) (s : Segment)
    (n : Nat)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = none)
    (ha : s.advanceFen = some (Nat.succ n)) :
    literalRefund c s = none := by
  simp [literalRefund, run, gate, he, hq, ht, ha]

theorem art3_served_no_literal_refund
    (c : Context) (s : Segment)
    (t : Nat) (p : Phase)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some p)
    (hs : s.provided = some true) :
    literalRefund c s = some 0 := by
  by_cases ha : s.advanceFen = some 0
  · simp [literalRefund, run, gate, he, hq, ha]
  · simp [literalRefund, run, gate, literalSlice,
      he, hq, ht, hp, hs, ha]

/-! ## S2: Article 949/950 consistency and open interpretations -/

theorem art949_bar_prevails
    (eligible : Option Bool) :
    netTransitionEligibility (some true) eligible =
      some false := by
  cases eligible <;> rfl

theorem art950_no_bar_preserves_input
    (eligible : Option Bool) :
    netTransitionEligibility (some false) eligible =
      eligible := by
  cases eligible <;> rfl

theorem transition_missing_bar :
    netTransitionEligibility none (some true) =
      none := rfl

/--
Normal transition and actual service are consistent with
both refund interpretations.

Article 950 eligibility is an external premise, not a
conclusion derived by this module.
-/
theorem art950_normal_transition_no_refund
    (c : Context) (s : Segment)
    (t n : Nat)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some .after)
    (ha : s.advanceFen = some (Nat.succ n))
    (hs : s.provided = some true)
    (hb : s.bar949 = some false)
    (hf : s.eligible950 = some true) :
    literalRefund c s = some 0 ∧
    integratedRefund c s = some 0 ∧
    netTransitionEligibility s.bar949 s.eligible950 =
      some true := by
  simp [literalRefund, integratedRefund, run, gate,
    literalSlice, integratedSlice,
    netTransitionEligibility,
    he, hq, ht, hp, ha, hs, hb, hf]

/--
Open interpretive difference:
actual performance plus a confirmed Article 949 fee bar.

The literal Article 3 route gives no positive refund;
the systematic candidate returns the allocated advance.
-/
theorem art949_prepaid_served_disagreement
    (c : Context) (s : Segment)
    (t n : Nat)
    (he : c.ended = some true)
    (hq : c.ownerClaim = some true)
    (ht : c.terminationDay = some t)
    (hp : classify s.startDay s.endDay t = some .after)
    (ha : s.advanceFen = some (Nat.succ n))
    (hs : s.provided = some true)
    (hb : s.bar949 = some true) :
    literalRefund c s = some 0 ∧
    integratedRefund c s = some (Nat.succ n) := by
  simp [literalRefund, integratedRefund, run, gate,
    literalSlice, integratedSlice,
    he, hq, ht, hp, ha, hs, hb]

/--
Where non-performance itself is established, Article 3
does not depend on resolving the Article 949 question.
-/
theorem art3_unserved_independent_of_949
    (s : Segment)
    (hs : s.provided = some false) :
    integratedSlice .after s =
      literalSlice .after s := by
  cases hb : s.bar949 with
  | none =>
    simp [integratedSlice, literalSlice, hb, hs]
  | some b =>
    cases b <;>
      simp [integratedSlice, literalSlice, hb, hs]

theorem art949_missing_bar_requires_review
    (s : Segment)
    (hs : s.provided = some true)
    (hb : s.bar949 = none) :
    integratedSlice .after s = none := by
  simp [integratedSlice, hs, hb]

/--
The temporal-scope question is kept separate from the
post-termination Article 949 dispute.
-/
theorem earlier_unserved_scope_disagreement
    (s : Segment) (n : Nat)
    (hs : s.provided = some false)
    (ha : s.advanceFen = some (Nat.succ n)) :
    literalSlice .before s = some (Nat.succ n) ∧
    prospectiveSlice .before s = none := by
  simp [literalSlice, prospectiveSlice, hs, ha]

/-! ## Settlement consistency -/

theorem combine_known (a b : Nat) :
    combine (some a) (some b) = some (a + b) :=
  rfl

theorem combine_missing_left (b : Option Nat) :
    combine none b = none := by
  cases b <;> rfl

theorem combine_missing_right (a : Option Nat) :
    combine a none = none := by
  cases a <;> rfl

theorem split_reconciled
    (c : Context) (a b : Segment)
    (x y total : Nat) (rule : SegmentRule)
    (h1 : a.startDay < a.endDay)
    (h2 : a.endDay = b.startDay)
    (h3 : b.startDay < b.endDay)
    (ha : a.advanceFen = some x)
    (hb : b.advanceFen = some y)
    (ht : x + y = total) :
    splitRefund c a b total rule =
      combine (run c a rule) (run c b rule) := by
  rw [splitRefund, ite_eq_left ⟨h1, h2, h3⟩, ha, hb]
  simp [ht]

theorem split_invalid_partition
    (c : Context) (a b : Segment)
    (total : Nat) (rule : SegmentRule)
    (h : ¬ (a.startDay < a.endDay ∧
      a.endDay = b.startDay ∧
      b.startDay < b.endDay)) :
    splitRefund c a b total rule = none := by
  simp [splitRefund, h]

theorem split_unreconciled
    (c : Context) (a b : Segment)
    (x y total : Nat) (rule : SegmentRule)
    (h1 : a.startDay < a.endDay)
    (h2 : a.endDay = b.startDay)
    (h3 : b.startDay < b.endDay)
    (ha : a.advanceFen = some x)
    (hb : b.advanceFen = some y)
    (ht : x + y ≠ total) :
    splitRefund c a b total rule = none := by
  rw [splitRefund, ite_eq_left ⟨h1, h2, h3⟩, ha, hb]
  simp [ht]

/-! ## Shared interpretation metadata -/

abbrev Case := Context × Segment

def phaseDomain (p : Phase) (x : Case) : Prop :=
  x.1.ended = some true ∧
  x.1.ownerClaim = some true ∧
  ∃ t : Nat,
    x.1.terminationDay = some t ∧
    classify x.2.startDay x.2.endDay t = some p

def positiveRefund (rule : SegmentRule) (x : Case) : Prop :=
  ∃ n : Nat, run x.1 x.2 rule = some (Nat.succ n)

def article3Basis : CnLaw.Interpretation.AuthorityBasis :=
  {
    kind := .judicialInterpretation
    sourceTitle :=
      "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释"
    documentNumber := "法释〔2020〕17号"
    effectiveDate := some 20210101
    scopeNote := "第3条；2020年修正版本"
  }

def literalPostCandidate :
    CnLaw.Interpretation.Candidate Case :=
  {
    id := "property-prepayment-literal-post"
    provisionId := "property_service_interp:3"
    methods := [.literal]
    basis := article3Basis
    status := .unverified
    applies := phaseDomain .after
    holds := positiveRefund literalSlice
  }

def integratedPostCandidate :
    CnLaw.Interpretation.Candidate Case :=
  {
    id := "property-prepayment-systematic-949"
    provisionId := "property_service_interp:3"
    methods := [.systematic, .purposive]
    basis := { article3Basis with scopeNote := "第3条与民法典第949条第2款的体系解释候选" }
    status := .unverified
    applies := phaseDomain .after
    holds := positiveRefund integratedSlice
  }

def literalEarlierCandidate :
    CnLaw.Interpretation.Candidate Case :=
  {
    id := "property-prepayment-earlier-literal"
    provisionId := "property_service_interp:3"
    methods := [.literal]
    basis := article3Basis
    status := .unverified
    applies := phaseDomain .before
    holds := positiveRefund literalSlice
  }

def prospectiveEarlierCandidate :
    CnLaw.Interpretation.Candidate Case :=
  {
    id := "property-prepayment-earlier-prospective"
    provisionId := "property_service_interp:3"
    methods := [.systematic]
    basis := article3Basis
    status := .unverified
    applies := phaseDomain .before
    holds := positiveRefund prospectiveSlice
  }

/-! ## Executable synthetic scenarios -/

def sampleContext : Context :=
  {
    ended := some true
    ownerClaim := some true
    terminationDay := some 10
  }

def unservedPost : Segment :=
  {
    startDay := 10
    endDay := 20
    advanceFen := some 6000
    provided := some false
    bar949 := some false
    eligible950 := some false
  }

def servedBefore : Segment :=
  {
    startDay := 0
    endDay := 10
    advanceFen := some 4000
    provided := some true
    bar949 := none
    eligible950 := none
  }

def normalTransition : Segment :=
  {
    unservedPost with
    provided := some true
    eligible950 := some true
  }

/-- Synthetic fixture; not reconstructed from a judgment. -/
def refusalAfterService : Segment :=
  { normalTransition with bar949 := some true }

/-- Actual service and a fee bar give opposite answers to the question
whether this rule itself establishes a positive refund. -/
theorem post_refund_witness :
    CnLaw.Interpretation.DisagreeOn
      (fun x => literalPostCandidate.applies x ∧ integratedPostCandidate.applies x)
      literalPostCandidate.holds integratedPostCandidate.holds := by
  refine ⟨(sampleContext, refusalAfterService), ⟨?_, ?_⟩, Or.inr ⟨⟨5999, rfl⟩, ?_⟩⟩
  · exact ⟨rfl, rfl, 10, rfl, rfl⟩
  · exact ⟨rfl, rfl, 10, rfl, rfl⟩
  · rintro ⟨n, h⟩
    change some 0 = some (Nat.succ n) at h
    cases h

/-- Only the broad reading establishes a positive amount directly.
The prospective reading leaves the earlier claim open. -/
theorem earlier_refund_witness :
    CnLaw.Interpretation.DisagreeOn
      (fun x => literalEarlierCandidate.applies x ∧ prospectiveEarlierCandidate.applies x)
      literalEarlierCandidate.holds prospectiveEarlierCandidate.holds := by
  refine ⟨(sampleContext, { servedBefore with provided := some false }),
    ⟨?_, ?_⟩, Or.inl ⟨⟨3999, rfl⟩, ?_⟩⟩
  · exact ⟨rfl, rfl, 10, rfl, rfl⟩
  · exact ⟨rfl, rfl, 10, rfl, rfl⟩
  · rintro ⟨n, h⟩
    change none = some (Nat.succ n) at h
    cases h

/- S1: positive baseline. -/
example :
    literalRefund sampleContext unservedPost =
      some 6000 := by decide

/- S1: change only the termination fact. -/
example :
    literalRefund
      { sampleContext with ended := some false }
      unservedPost = some 0 := by decide

/- S1: change only the prepaid amount. -/
example :
    literalRefund sampleContext
      { unservedPost with advanceFen := some 0 } =
        some 0 := by decide

/- One-fen positive boundary. -/
example :
    literalRefund sampleContext
      { unservedPost with advanceFen := some 1 } =
        some 1 := by decide

/- S1: owner does not request the refund. -/
example :
    literalRefund
      { sampleContext with ownerClaim := some false }
      unservedPost = some 0 := by decide

/- Missing evidence is distinct from established falsity. -/
example :
    literalRefund
      { sampleContext with ended := none }
      unservedPost = none := by decide

example :
    literalRefund
      { sampleContext with ownerClaim := none }
      unservedPost = none := by decide

example :
    literalRefund
      { sampleContext with terminationDay := none }
      unservedPost = none := by decide

example :
    literalRefund sampleContext
      { unservedPost with advanceFen := none } =
        none := by decide

example :
    literalRefund sampleContext
      { unservedPost with provided := none } =
        none := by decide

/- S2: change only the actual performance fact. -/
example :
    literalRefund sampleContext
      { unservedPost with provided := some true } =
        some 0 := by decide

/- Exact externally allocated settlement: 4000 + 6000. -/
example :
    splitRefund sampleContext servedBefore unservedPost
      10000 literalSlice = some 6000 := by decide

/- Change only total allocation by one fen. -/
example :
    splitRefund sampleContext servedBefore unservedPost
      9999 literalSlice = none := by decide

/- Change only the second segment's start: overlap. -/
example :
    splitRefund sampleContext servedBefore
      { unservedPost with startDay := 9 }
      10000 literalSlice = none := by decide

/- Change only the second segment's start: gap. -/
example :
    splitRefund sampleContext servedBefore
      { unservedPost with startDay := 11 }
      10000 literalSlice = none := by decide

/- Crossing termination is not allocated automatically. -/
example :
    literalRefund sampleContext
      { unservedPost with startDay := 9 } =
        none := by decide

/- Empty interval. -/
example :
    literalRefund sampleContext
      { unservedPost with endDay := 10 } =
        none := by decide

/- Normal transition. -/
example :
    literalRefund sampleContext normalTransition =
      some 0 ∧
    integratedRefund sampleContext normalTransition =
      some 0 := by decide

/- Only Article 949 bar changes; competing interpretations. -/
example :
    literalRefund sampleContext refusalAfterService =
      some 0 ∧
    integratedRefund sampleContext refusalAfterService =
      some 6000 ∧
    netTransitionEligibility
      refusalAfterService.bar949
      refusalAfterService.eligible950 = some false :=
  by decide

/- Unknown Article 949 bar does not become compliance. -/
example :
    integratedRefund sampleContext
      { normalTransition with bar949 := none } =
        none := by decide

/- Earlier unserved period: temporal-scope interpretation. -/
example :
    literalRefund sampleContext
      { servedBefore with provided := some false } =
        some 4000 ∧
    prospectiveRefund sampleContext
      { servedBefore with provided := some false } =
        none := by decide

/-! ## Reproducible demonstration -/

def demoOutput : IO Unit := do
  IO.println "PropertyPrepayment: synthetic scenarios"
  IO.println s!"S1 unserved: {repr (literalRefund sampleContext unservedPost)}"
  IO.println s!"S2 split: {repr (splitRefund sampleContext servedBefore unservedPost 10000 literalSlice)}"
  IO.println s!"S2 normal transition: {repr (integratedRefund sampleContext normalTransition)}"
  IO.println s!"S2 refusal/literal: {repr (literalRefund sampleContext refusalAfterService)}"
  IO.println s!"S2 refusal/systematic: {repr (integratedRefund sampleContext refusalAfterService)}"

end CnLaw.Semantics.PropertyPrepayment

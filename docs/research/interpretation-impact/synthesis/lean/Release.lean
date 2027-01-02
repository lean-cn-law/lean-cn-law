import Tight
/- The central release criterion. Domains contain *jointly* feasible,
   admitted alternatives. The outer policy certifies authority, target and
   the evidence for being in this port. Unknown or invalid policy is NOT
   inferred from the model. This checks an answer set, not old signatures. -/
namespace S2Release
open S2Range S2Transport S2Route RuleGauge RuleGauge.Contest

structure Record where
  docket : Docket
  moment : Stage
  domain : Alternatives → Prop
  evidence : Evidence
  impact : Impact
  loss : Bool

def qualified (r : Record) := clearFor r.evidence ∧ r.impact ≠ .none ∧ ∃ a, r.domain a
def shown (r : Record) (a : Alternatives) :=
  dispose r.evidence (asSubject r.docket) (asPhase r.moment) r.impact a r.loss
def answers (r : Record) := image r.domain (shown r)
def same (r t : Record) :=
  r.moment = t.moment ∧
  ∀ b, may r.domain r.docket b ↔ may t.domain t.docket b

theorem on_domain (r : Record) (h : qualified r) (a : Alternatives) :
    shown r a = .upheld (port r.moment r.docket a) :=
  actual _ _ _ _ _ _ h.1 h.2.1

theorem actual_sets (r t : Record) (h : qualified r) (k : qualified t) :
    answers r = answers t ↔ same r t := by
  unfold answers same
  rw [← transfer_sets r.domain t.domain r.docket t.docket r.moment t.moment h.2.2]
  rw [image_iff,image_iff]
  simp only [accounts,on_domain r h,on_domain t k,Disposal.upheld.injEq]

-- Least by inclusion under the fixed policy. Failure of an applicability
-- condition means reopen this port, not that legal relief is unavailable.
def eligiblePair (valid : Prop) (r t : Record) :=
  valid ∧ qualified r ∧ qualified t

theorem minimum_redo {I : Type} (r t : I → Record) (valid redo : I → Prop) :
    U2147.Safe (fun i => eligiblePair (valid i) (r i) (t i))
      (fun i => answers (r i)) (fun i => answers (t i)) redo ↔
    ∀ i, (¬ (eligiblePair (valid i) (r i) (t i) ∧ same (r i) (t i))) → redo i := by
  rw [U2147.least]
  constructor
  · intro h i missing
    apply h i
    rintro ⟨ok,eq⟩
    exact missing ⟨ok,(actual_sets _ _ ok.2.1 ok.2.2).mp eq⟩
  · intro h i missing
    apply h i
    rintro ⟨ok,co⟩
    exact missing ⟨ok,(actual_sets _ _ ok.2.1 ok.2.2).mpr co⟩

-- There is no need to identify the individual supplier to compare sets of
-- remedy *types*. The theorem explicitly does not identify a winner.
theorem multiple (r : Record) (ok : qualified r)
    (a : may r.domain r.docket false) (b : may r.domain r.docket true) :
    ∃ x y, x ≠ y ∧ answers r x ∧ answers r y := by
  obtain ⟨t,ht,et⟩ := a
  obtain ⟨u,hu,eu⟩ := b
  refine ⟨shown r t,shown r u,?_,⟨t,ht,rfl⟩,⟨u,hu,rfl⟩⟩
  rw [on_domain r ok,on_domain r ok]
  unfold port
  rw [et,eu]
  intro eq
  cases ((effect_iff ..).mp (Disposal.upheld.inj eq)).2

-- Empty rows and any missing gate cannot become a positive release by
-- observing the same blank report twice.
theorem no_vacuity {I : Type} (r t : I → Record) (valid redo : I → Prop)
    (ok : U2147.Safe (fun i => eligiblePair (valid i) (r i) (t i))
      (fun i => answers (r i)) (fun i => answers (t i)) redo)
    (i : I) (empty : ∀ a, ¬ (t i).domain a) : redo i := by
  apply (minimum_redo ..).mp ok i
  rintro ⟨⟨_,_,_,_,a,h⟩,_⟩
  exact empty _ h
end S2Release

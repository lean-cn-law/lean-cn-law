import Envelope
import Source
namespace Link41
open Env41 Source40 Cert40 Text31
variable {W X T K J Q I : Type}

def scope (law : W → Prop) (target : W → Head → Prop) (x : W × Head) :=
  law x.1 ∧ target x.1 x.2
def report (code : W → X) (d : X → Front T K J) (facts : W → J → Prop)
    (x : W × Head) := reading (d (code x.1)) (facts x.1) x.2

/-- Each attempt to include a missing result and witnesses for all positive
    groups must either violate a group or eventually force a forbidden item. -/
def rejects (b : Book (W × Head) I) (r : W × Head → Prop) :=
  ∀ x, ¬r x → ∀ f, (∀ i, b.yes i (f i)) →
    ∃ z, hull b f (· = x) z ∧ ¬b.allow z

theorem certificate (b : Book (W × Head) I) (r : W × Head → Prop) :
    rejects b r ↔ uniform b r := by
  rw [uniformIff]
  constructor
  · intro h x n f v
    obtain ⟨z,t,a⟩ := h x n f v.1
    exact a (v.2 z t)
  · intro h x n f p
    have d := Classical.not_forall.mp (show ¬(∀ z, hull b f (· = x) z → b.allow z)
      from fun v => h x n f ⟨p,v⟩)
    obtain ⟨z,a⟩ := d
    exact ⟨z,Classical.byContradiction fun m => a fun t => (m t).elim,fun u => a fun _ => u⟩

theorem release (p : Panel X Q) (law : W → Prop) (code : W → X)
    (target : W → Head → Prop) (d : X → Front T K J)
    (facts : W → J → Prop) (bits : X → J → Bool)
    (e : Evidence p law code)
    (atom : ∀ w, law w → ∀ j, bits (code w) j = true ↔ facts w j)
    (b : Book (W × Head) I)
    (source : fits b (scope law target))
    (audit : rejects b (report code d facts))
    (licensed : ∀ w a, law w → code w ∈ p.seed →
      reading (d (code w)) (facts w) a → target w a)
    (done : pending (emit (fun x => result (d x) (bits x)) p.seed)
      (emit (fun x => result (d x) (bits x)) (hi p)) = []) :
    ∀ a, (∃ w, law w ∧ target w a) ↔ a ∈ emit (fun x => result (d x) (bits x)) p.seed :=
  endToEnd p law code target d facts bits e atom
    (fun w a l h => (certificate b _).mp audit _ source (w,a) ⟨l,h⟩)
    licensed done

/-- Exact for the least external theory. For open worlds a closed overapproximation
    alone is insufficient to identify a hidden target. -/
theorem leastOnly {A : Type} (base r : A → Prop) (rules : (A → Prop) → A → Prop)
    (t : A → Prop) (anchor : ∀ x, t x ↔ R41A.Reach base rules x) :
    (∀ x, t x → r x) ↔ ∃ inv : A → Prop,
      (∀ a, base a → inv a) ∧ (∀ p a, rules p a → (∀ x, p x → inv x) → inv a) ∧
        ∀ x, inv x → r x := by
  simp only [anchor]
  exact R41A.coverage_iff _ _ _

def unreachable (p : Fin 3 → Prop) (x : Fin 3) : Prop :=
  p 1 ∧ x = 2
theorem extraPremise :
    (∀ x, R41A.Reach (· = 0) unreachable x → x ≠ 2) ∧
    ¬ (∀ p a, unreachable p a → (∀ x, p x → x ≠ 2) → a ≠ 2) := by
  constructor
  · refine (R41A.coverage_iff (· = 0) (· ≠ 2) unreachable).mpr ?_
    refine ⟨(· = 0),fun _ h => h,?_,?_⟩
    · intro p a rule inside
      have n := inside 1 rule.1
      contradiction
    · rintro _ rfl
      decide
  · intro h
    exact h (· = 1) 2 ⟨rfl,rfl⟩ (by rintro _ rfl; decide) rfl
end Link41

#print axioms Link41.certificate
#print axioms Link41.release
#print axioms Link41.leastOnly
#print axioms Link41.extraPremise

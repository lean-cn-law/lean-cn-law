import Inbox53
namespace Disposition53
open Inbox53
variable {J X E V I : Type}
inductive Flag where
  | none | retained | changed | both
  deriving Repr, DecidableEq

def mark (same other : Bool) : Flag :=
  match same, other with
  | false, false => .none
  | true, false => .retained
  | false, true => .changed
  | true, true => .both

def signal [DecidableEq V] (ys : List X) (v : X → V) (old : V) :=
  mark (ys.any fun x => decide (v x = old)) (ys.any fun x => decide (v x ≠ old))

def answer (p : X → Prop) (v : X → V) (old : V) (f : Flag) : Prop :=
  match f with
  | .none => ¬∃ x, p x
  | .retained => (∃ x, p x) ∧ ∀ x, p x → v x = old
  | .changed => (∃ x, p x) ∧ ∀ x, p x → v x ≠ old
  | .both => (∃ x, p x ∧ v x = old) ∧ ∃ x, p x ∧ v x ≠ old

theorem signalExact [DecidableEq V] (ys : List X) (p : X → Prop)
    (registered : ∀ x, x ∈ ys ↔ p x) (v : X → V) (old : V) (f : Flag) :
    signal ys v old = f ↔ answer p v old f := by
  have eq : (ys.any fun x => decide (v x = old)) = true ↔ ∃ x, p x ∧ v x = old := by
    simp [registered]
  have ne : (ys.any fun x => decide (v x ≠ old)) = true ↔ ∃ x, p x ∧ v x ≠ old := by
    simp [registered]
  have live : (∃ x, p x) ↔ ((∃ x, p x ∧ v x = old) ∨ ∃ x, p x ∧ v x ≠ old) := by
    constructor
    · rintro ⟨x,m⟩
      by_cases h : v x = old
      · exact .inl ⟨x,m,h⟩
      · exact .inr ⟨x,m,h⟩
    · rintro (⟨x,m,_⟩ | ⟨x,m,_⟩) <;> exact ⟨x,m⟩
  have keep : (∀ x, p x → v x = old) ↔ ¬ ∃ x, p x ∧ v x ≠ old := by simp
  have lost : (∀ x, p x → v x ≠ old) ↔ ¬ ∃ x, p x ∧ v x = old := by simp
  unfold signal
  cases f <;> simp only [answer,keep,lost,live,← eq,← ne] <;>
    cases (ys.any fun x => decide (v x = old)) <;>
    cases (ys.any fun x => decide (v x ≠ old)) <;> decide

variable [DecidableEq J] [DecidableEq E] [DecidableEq X] [DecidableEq V]
  (flow : J → X → List (E × X)) (r : Batch J E) (js : List J) (init : List X)
  (v : I → X → V) (old : I → V)
def verdict (i : I) := signal (solve flow r js init) (v i) (old i)
def todo (i : I) := verdict flow r js init v old i ≠ .retained
def safe (review : I → Prop) := ∀ i, ¬ review i →
  (∃ x, consistent flow js init r x) ∧
  ∀ x, consistent flow js init r x → v i x = old i

theorem fidelity (dummy : E) (i : I) (f : Flag) :
    verdict flow r js init v old i = f ↔
      answer (consistent flow js init r) (v i) (old i) f :=
  signalExact _ _ (Inbox53.exact flow r dummy js init) _ _ _

/-- Least review by inclusion for fixed labels. A conflict routes to intake
repair first. The theorem does not require humans to inspect every item. -/
theorem least (dummy : E) (review : I → Prop) :
    safe flow r js init v old review ↔ ∀ i, todo flow r js init v old i → review i := by
  constructor
  · intro h i m
    apply Classical.byContradiction
    exact fun no => m ((fidelity flow r js init v old dummy i .retained).mpr (h i no))
  · intro h i no
    apply (fidelity flow r js init v old dummy i .retained).mp
    exact Classical.byContradiction (fun u => no (h i u))

theorem shrink (dummy : E) (more : Batch J E) (sub : r ⊆ more)
    (live : ∃ x, consistent flow js init more x) (i : I)
    (changed : todo flow more js init v old i) : todo flow r js init v old i := by
  intro stable
  have previous := (fidelity flow r js init v old dummy i .retained).mp stable
  exact changed ((fidelity flow more js init v old dummy i .retained).mpr
    ⟨live,fun x h => previous.2 x (refineRows flow js init r more sub x h)⟩)

theorem replay (dummy : E) (s : Batch J E) (eq : ∀ x, x ∈ r ↔ x ∈ s) (i : I) :
    verdict flow r js init v old i = verdict flow s js init v old i := by
  have same : consistent flow js init r = consistent flow js init s :=
    funext fun y => propext (reorder flow js init r s eq y)
  have w := (fidelity flow r js init v old dummy i _).mp rfl
  rw [same] at w
  exact ((fidelity flow s js init v old dummy i _).mpr w).symm
end Disposition53

#print axioms Disposition53.signalExact
#print axioms Disposition53.fidelity
#print axioms Disposition53.least
#print axioms Disposition53.shrink
#print axioms Disposition53.replay

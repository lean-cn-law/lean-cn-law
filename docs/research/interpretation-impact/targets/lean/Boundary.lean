import Envelopes
namespace Boundary
open Signed Envelopes
variable {Q A W X : Type}

/-- Represent both attainable answers to a single Boolean question, including no reading. -/
def can (worlds : A → Prop) (ask : A → Prop) (b : Bool) :=
  ∃ x, worlds x ∧ (ask x ↔ b = true)
def spec (z : Flag) : Bool → Prop
  | true => z = .mandatory ∨ z = .variableReading
  | false => z = .absent ∨ z = .variableReading

theorem spectrum (rs : List (List Q)) (hit : Q → Bool) (b : Bool) :
    spec (flag rs hit) b ↔ can (· ∈ rs) (Hit hit) b := by
  have hc := correct rs hit
  have occ : rs ≠ [] → ∃ x, x ∈ rs := List.exists_mem_of_ne_nil _
  generalize flag rs hit = z at *
  cases z <;> cases b <;> simp [Judgement,spec,can] at hc ⊢ <;> grind

/-- Missing syntactic parses need not lose any distinction of a fixed question.
    Conversely every externally attainable sign and every reported sign needs a witness. -/
theorem exact_at (rs : List (List Q)) (hit : Q → Bool)
    (real : W → Prop) (ask : W → Prop) :
    (∀ b, spec (flag rs hit) b ↔ can real ask b) ↔
    ((∀ w, real w → ∃ r ∈ rs, Hit hit r ↔ ask w) ∧
     (∀ r ∈ rs, ∃ w, real w ∧ (ask w ↔ Hit hit r))) := by
  simp only [spectrum]
  constructor
  · intro h
    constructor
    · intro w hw
      by_cases a : ask w
      · obtain ⟨r,m,t⟩ := (h true).mpr ⟨w,hw,by simp [a]⟩
        exact ⟨r,m,t.trans (by simp [a])⟩
      · obtain ⟨r,m,t⟩ := (h false).mpr ⟨w,hw,by simp [a]⟩
        exact ⟨r,m,t.trans (by simp [a])⟩
    · intro r hr
      by_cases a : Hit hit r
      · obtain ⟨w,m,t⟩ := (h true).mp ⟨r,hr,by simp [a]⟩
        exact ⟨w,m,t.trans (by simp [a])⟩
      · obtain ⟨w,m,t⟩ := (h false).mp ⟨r,hr,by simp [a]⟩
        exact ⟨w,m,t.trans (by simp [a])⟩
  · rintro ⟨f,g⟩ b
    constructor
    · rintro ⟨r,m,t⟩
      obtain ⟨w,n,u⟩ := g r m
      exact ⟨w,n,u.trans t⟩
    · rintro ⟨w,n,t⟩
      obtain ⟨r,m,u⟩ := f w n
      exact ⟨r,m,u.trans t⟩

/-- If two signs differ on the same exposed data there is no exact readout. -/
theorem need (view : W → X) (goal : W → A)
    (x y : W) (same : view x = view y) (diff : goal x ≠ goal y) :
    ¬ ∃ decode : X → A, ∀ w, decode (view w) = goal w := by
  rintro ⟨f,h⟩
  exact diff ((h x).symm.trans ((congrArg f same).trans (h y)))

/-- Both mention the object and contain one negative. Negation count erases its type. -/
theorem lost_scope (q : Q) :
   ¬ ∃ decode : Nat → List (Goal Q), ∀ inner : Bool, decode 1 =
       leaf (step (if inner then .inner else .outer) {}) (some q) := by
  apply need (fun _ => 1) _ false true rfl
  simp [step,leaf]

/-- Exact information requirement for a lone return target. The request verb is fixed.
    The input worlds have already been restricted to the admissible ones. -/
theorem return_key (view : W → X) (cash : W → Bool) :
   (∃ f : X → Bool, ∀ w, f (view w) = cash w) ↔
     ∀ x y, view x = view y → cash x = cash y := by
  classical
  constructor
  · rintro ⟨f,h⟩ x y e
    exact (h x).symm.trans ((congrArg f e).trans (h y))
  · intro refine
    refine ⟨fun z => decide (∃ w, view w = z ∧ cash w = true),?_⟩
    intro w
    have e : (∃ v, view v = view w ∧ cash v = true) ↔ cash w = true := by
      exact ⟨fun ⟨v,h,t⟩ => (refine v w h).symm.trans t,fun t => ⟨w,rfl,t⟩⟩
    simp [e]

def alternatives (hasOther : Bool) (kinds : List Bool) :=
  kinds.map fun cash => if hasOther || cash then [()] else []

theorem uncertain : flag (alternatives false [false,true]) (fun _ => true) = .variableReading ∧
    flag (alternatives true [false,true]) (fun _ => true) = .mandatory ∧
    flag (alternatives false []) (fun _ => true) = .unparsed := by decide

/-- A fixed filing can be disposed of procedurally or on the merits in this product model.
    This is not a statement that both courses are always legally available. -/
theorem no_disposition (x : X) :
    ¬ ∃ f : X → Bool, ∀ heard : Bool, f x = heard :=
  need (fun _ => x) (fun b => b) false true rfl (by decide)

end Boundary

#print axioms Boundary.spectrum
#print axioms Boundary.exact_at
#print axioms Boundary.need
#print axioms Boundary.lost_scope
#print axioms Boundary.return_key
#print axioms Boundary.uncertain
#print axioms Boundary.no_disposition

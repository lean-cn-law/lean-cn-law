namespace Audit17
open Ground17 Space17 Origin17
variable {A I : Type}
def Barrier (b : List (Rule A)) (cut : A → Prop) :=
  ∀ r ∈ b, cut r.give → ∃ a ∈ r.need, cut a

theorem excluded {b : List (Rule A)} {cut : A → Prop} (h : Barrier b cut)
    (a : A) (p : Proved b a) : ¬cut a := by
  induction p with
  | via r m _ ih =>
    intro trapped
    obtain ⟨z,k,w⟩ := h r m trapped
    exact ih z k w

theorem dual (b : List (Rule A)) (x : A) :
    ¬Proved b x ↔ ∃ cut : A → Prop, cut x ∧ Barrier b cut := by
  constructor
  · intro no
    refine ⟨fun z => ¬Proved b z,no,?_⟩
    intro r m v
    apply Classical.byContradiction
    intro quiet
    exact v (.via r m (fun a h => Classical.byContradiction (fun u => quiet ⟨a,h,u⟩)))
  · rintro ⟨cut,q,h⟩ p
    exact excluded h x p q

-- Source gating is by the entire rule. The caller must establish the scope and version.
inductive Licensed (b : List (Rule A)) (allow : Rule A → Prop) : A → Prop where
  | usingRule (r : Rule A) (member : r ∈ b) (permitted : allow r)
      (parents : ∀ a ∈ r.need, Licensed b allow a) : Licensed b allow r.give

theorem gate (b : List (Rule A)) (allow : Rule A → Prop) (check : Rule A → Bool)
    (verified : ∀ r ∈ b, check r = true ↔ allow r) (a : A) :
    Proved (b.filter check) a ↔ Licensed b allow a := by
  constructor
  · intro p
    induction p with
    | via r m _ ih =>
      have u := List.mem_filter.mp m
      exact .usingRule r u.1 ((verified r u.1).mp u.2) ih
  · intro p
    induction p with
    | usingRule r m e _ ih =>
      exact .via r (List.mem_filter.mpr ⟨m,(verified r m).mpr e⟩) ih

variable [DecidableEq A] [DecidableEq I]
theorem checked (tag : A → Option I) (keys : List I) (vs : List (Veto A))
    (b : List (Rule A)) (allow : Rule A → Prop) (check : Rule A → Bool)
    (verified : ∀ r ∈ b, check r = true ↔ allow r) (xs : List A) :
    xs ∈ generate tag keys vs (b.filter check) ↔
      Fits tag keys vs (Licensed b allow) (Licensed b allow) xs := by
  have eq := gate b allow check verified
  rw [exactSpace]
  exact ⟨more (fun a => (eq a).mp) (fun a => (eq a).mpr),
    more (fun a => (eq a).mpr) (fun a => (eq a).mp)⟩

def extras (b : List (Rule A)) (reference : List A) :=
  (close b).filter (fun a => decide (a ∉ reference))
def missing (b : List (Rule A)) (reference : List A) :=
  let got := close b
  reference.filter (fun a => decide (a ∉ got))
theorem missingIff (b : List (Rule A)) (reference : List A) (a : A) :
    a ∈ missing b reference ↔
      a ∈ reference ∧ ∃ c : A → Prop, c a ∧ Barrier b c := by
  simp only [missing,List.mem_filter,decide_eq_true_eq,← dual,closeIff]
theorem perfect (b : List (Rule A)) (ref : List A) :
    (extras b ref = [] ∧ missing b ref = []) ↔
      Preserves b (fun a => a ∈ ref) ∧ NoIslands b (fun a => a ∈ ref) := by
  rw [← characterize]
  have aux (x : List A) : x = [] ↔ ∀ a, a ∉ x := by
    cases x with
    | nil => simp
    | cons h t => exact iff_of_false (by simp) (fun w => w h (by simp))
  rw [aux,aux]
  simp only [extras,missing,List.mem_filter,decide_eq_true_eq,closeIff]
  constructor
  · rintro ⟨u,v⟩ a
    exact ⟨fun h => Classical.byContradiction (fun w => u a ⟨h,w⟩),
           fun h => Classical.byContradiction (fun w => v a ⟨h,w⟩)⟩
  · intro eq
    exact ⟨fun a h => h.2 ((eq a).mp h.1),fun a h => h.2 ((eq a).mpr h.1)⟩
-- The same source identifier can be attached to a different conclusion.
def twin : List (Rule Bool) := [⟨1,[],true⟩,⟨1,[],false⟩]
theorem idOnly :
    false ∈ close (twin.filter (fun r => r.src == 1)) ∧
    false ∉ close (twin.filter (fun r => r.src == 1 && r.give)) := by decide
end Audit17

#print axioms Audit17.excluded
#print axioms Audit17.dual
#print axioms Audit17.gate
#print axioms Audit17.checked
#print axioms Audit17.missingIff
#print axioms Audit17.perfect
#print axioms Audit17.idOnly

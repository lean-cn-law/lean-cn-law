import Std

namespace Ground57

universe u
abbrev Family (α : Type u) := α → Prop
abbrev Operator (α : Type u) := Family α → Family α

variable {α : Type u} {F : Operator α}

def Below (A B : Family α) : Prop := ∀ x, A x → B x
def Increasing (T : Operator α) : Prop :=
  ∀ A B, Below A B → Below (T A) (T B)
def Compatible (T : Operator α) (L : Family α) : Prop :=
  Below (T L) L ∧ Below L (T L)

def least (T : Operator α) (x : α) : Prop :=
  ∀ B : Family α, Below (T B) B → B x
def greatest (T : Operator α) (x : α) : Prop :=
  ∃ A : Family α, Below A (T A) ∧ A x

theorem bounds {L : Family α} (h : Compatible F L) :
    Below (least F) L ∧ Below L (greatest F) :=
  ⟨fun _ hx => hx L h.1, fun _ hx => ⟨L, h.2, hx⟩⟩
#print axioms Ground57.bounds

theorem least_fixed (hm : Increasing F) : Compatible F (least F) := by
  have closed : Below (F (least F)) (least F) := by
    intro x hx B hB
    exact hB x (hm (least F) B (fun _ hy => hy B hB) x hx)
  exact ⟨closed, fun _ hx => hx (F (least F)) (hm _ _ closed)⟩
#print axioms Ground57.least_fixed

theorem greatest_fixed (hm : Increasing F) : Compatible F (greatest F) := by
  have supported : Below (greatest F) (F (greatest F)) := by
    intro x hx
    obtain ⟨A, hA, ha⟩ := hx
    exact hm A (greatest F) (fun _ hy => ⟨A, hA, hy⟩) x (hA x ha)
  exact ⟨fun _ hx => ⟨F (greatest F), hm _ _ supported, hx⟩, supported⟩
#print axioms Ground57.greatest_fixed

theorem sharp (hm : Increasing F) (x : α) :
    (least F x ↔ ∀ L : Family α, Compatible F L → L x) ∧
    (greatest F x ↔ ∃ L : Family α, Compatible F L ∧ L x) := by
  constructor
  · exact ⟨fun hx _ h => (bounds h).1 x hx, fun h => h _ (least_fixed hm)⟩
  · constructor
    · exact fun hx => ⟨greatest F, greatest_fixed hm, hx⟩
    · rintro ⟨L, h, hx⟩
      exact (bounds h).2 x hx
#print axioms Ground57.sharp

theorem exact_iff (hm : Increasing F) :
    (∀ L : Family α, Compatible F L → ∀ x, L x ↔ least F x) ↔
    Below (greatest F) (least F) := by
  constructor
  · exact fun h x => (h _ (greatest_fixed hm) x).mp
  · intro collapse L h x
    exact ⟨fun hx => collapse x ((bounds h).2 x hx), (bounds h).1 x⟩
#print axioms Ground57.exact_iff

-- D may overlap B, but x must be genuinely new.
theorem gap_iff (hm : Increasing F) (x : α) :
    (greatest F x ∧ ¬ least F x) ↔
    ∃ B D : Family α, Compatible F B ∧ ¬ B x ∧ D x ∧
      Below D (F (fun y => B y ∨ D y)) := by
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨least F, greatest F, least_fixed hm, hn, hx, ?_⟩
    intro y hy
    exact hm (greatest F) (fun z => least F z ∨ greatest F z)
      (fun _ h => Or.inr h) y ((greatest_fixed hm).2 y hy)
  · rintro ⟨B, D, hB, hn, hx, hD⟩
    let A : Family α := fun y => B y ∨ D y
    have ha : Below A (F A) := by
      intro y hy
      rcases hy with hb | hd
      · exact hm B A (fun _ h => Or.inl h) y (hB.2 y hb)
      · exact hD y hd
    exact ⟨⟨A, ha, Or.inr hx⟩, fun h => hn (h B hB.1)⟩
#print axioms Ground57.gap_iff

theorem force_at {r : α → α → Prop} (hm : Increasing F)
    (cut : ∀ x, greatest F x → F (fun y => r y x ∧ greatest F y) x)
    {x : α} (access : Acc r x) : greatest F x → least F x := by
  induction access with
  | intro z _ ih =>
    intro hz
    exact (least_fixed hm).1 z
      (hm (fun y => r y z ∧ greatest F y) (least F)
        (fun y hy => ih y hy.1 hy.2) z (cut z hz))
#print axioms Ground57.force_at

-- E and R are supplied independently of the external target L.
def step (E : Family α) (R : α → Family α → Prop) : Operator α :=
  fun S x => E x ∨ ∃ P : Family α, R x P ∧ Below P S

theorem step_mono (E : Family α) (R : α → Family α → Prop) :
    Increasing (step E R) := by
  intro A B h x hx
  rcases hx with he | ⟨P, hp, ha⟩
  · exact Or.inl he
  · exact Or.inr ⟨P, hp, fun y hy => h y (ha y hy)⟩
#print axioms Ground57.step_mono

theorem rule_certificate (E : Family α) (R : α → Family α → Prop)
    {r : α → α → Prop} (wf : WellFounded r)
    (trim : ∀ x P, R x P → step E R (fun y => r y x ∧ P y) x) :
    Below (greatest (step E R)) (least (step E R)) := by
  have hm := step_mono E R
  let G := greatest (step E R)
  have cut : ∀ x, G x → step E R (fun y => r y x ∧ G y) x := by
    intro x hx
    rcases (greatest_fixed hm).2 x hx with he | ⟨P, hp, hs⟩
    · exact Or.inl he
    · exact hm (fun y => r y x ∧ P y) (fun y => r y x ∧ G y)
        (fun y hy => ⟨hy.1, hs y hy.2⟩) x (trim x P hp)
  exact fun x => force_at hm cut (wf.apply x)
#print axioms Ground57.rule_certificate

theorem external_exact (E L : Family α) (R : α → Family α → Prop)
    (collapse : Below (greatest (step E R)) (least (step E R)))
    (seeds : Below E L)
    (valid : ∀ x P, R x P → Below P L → L x)
    (explain : ∀ x, L x → E x ∨ ∃ P : Family α, R x P ∧ Below P L) :
    ∀ x, L x ↔ least (step E R) x := by
  have fit : Compatible (step E R) L := by
    refine ⟨?_, explain⟩
    intro x hx
    rcases hx with he | ⟨P, hp, hs⟩
    · exact seeds x he
    · exact valid x P hp hs
  exact (exact_iff (step_mono E R)).mpr collapse L fit
#print axioms Ground57.external_exact

-- none is an unrelated root. Only some false can acquire an extra direct basis.
def basis (e : Prop) : Family (Option Bool)
  | none => True
  | some b => b = false ∧ e

def cites : Option Bool → Family (Option Bool) → Prop
  | none, _ => False
  | some b, P => P (some (!b))

def pairModel (e : Prop) : Family (Option Bool)
  | none => True
  | some _ => e

theorem cycle_test (e : Prop) :
    least (step (basis e) cites) none ∧
    ∀ b : Bool, greatest (step (basis e) cites) (some b) ∧
      (least (step (basis e) cites) (some b) ↔ e) := by
  have closed : Below (step (basis e) cites (pairModel e)) (pairModel e) := by
    intro i hi
    cases i with
    | none => exact True.intro
    | some b =>
      rcases hi with he | ⟨P, hp, hs⟩
      · exact he.2
      · exact hs (some (!b)) hp
  have top : Below (fun _ => True) (step (basis e) cites (fun _ => True)) := by
    intro i _
    cases i with
    | none => exact Or.inl True.intro
    | some b => exact Or.inr ⟨fun _ => True, True.intro, fun _ h => h⟩
  constructor
  · intro S hs
    exact hs none (Or.inl True.intro)
  · intro b
    refine ⟨⟨fun _ => True, top, True.intro⟩, ?_⟩
    constructor
    · exact fun h => h (pairModel e) closed
    · intro he S hs
      have a : S (some false) := hs (some false) (Or.inl ⟨rfl, he⟩)
      cases b with
      | false => exact a
      | true => exact hs (some true) (Or.inr ⟨S, a, fun _ h => h⟩)
#print axioms Ground57.cycle_test

theorem unsupported_cycle (b : Bool) :
    greatest (step (basis False) cites) (some b) ∧
    ¬ least (step (basis False) cites) (some b) :=
  ⟨((cycle_test False).2 b).1, ((cycle_test False).2 b).2.mp⟩
#print axioms Ground57.unsupported_cycle

end Ground57

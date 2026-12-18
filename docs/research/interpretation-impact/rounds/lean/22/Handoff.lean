namespace Handoff22
open Projection22 Lex22
variable {A B I G V T : Type}

-- W is the set of independently admitted candidates. U may be an over-approximation.
def supported (G : Type) (f : B → I → V) (w u : B → Prop) :=
  ∀ x, u x → ∀ p : G → I, ∃ y, w y ∧ ∀ g, f y (p g) = f x (p g)
def safePanel (G : Type) (f : B → I → V) (w u : B → Prop) :=
  ∀ gate : G → I → V → Prop, (∀ y, w y → ¬ fails f gate y) →
    ∀ x, u x → ¬ fails f gate x

theorem tight (G : Type) (f : B → I → V) (w u : B → Prop) (sub : ∀ x, w x → u x) :
    safePanel G f w u ↔ supported G f w u := by
  constructor
  · intro h
    have d : detects G f u w := by
      intro gate x ux n
      apply Classical.byContradiction
      intro bad
      exact h gate (fun y wy z => bad ⟨y,sub y wy,wy,z⟩) x ux n
    intro x ux p
    obtain ⟨y,_,s,a⟩ := (sharp G f u w).mp d x ux p
    exact ⟨y,s,a⟩
  · intro h gate no x ux n
    obtain ⟨p,v⟩ := (certificate _ _ _).mp n
    obtain ⟨y,wy,t⟩ := h x ux p
    exact no y wy ((certificate _ _ _).mpr ⟨p,fun g => by rw [t g]; exact v g⟩)

theorem fromText [DecidableEq A] (dict : List (Part A T)) (doc : List A) (read : List T → List B)
    (w real : B → Prop) (f : B → I → V) (gate : G → I → V → Prop)
    (encloses : ∀ x, real x → ∃ p, spells dict doc p ∧ x ∈ read (p.map Prod.snd))
    (licensed : ∀ x, w x → real x)
    (tests : supported G f w (fun x => x ∈ generate dict doc read))
    (clean : ∀ y, w y → ¬ fails f gate y) :
    ∀ x, real x → ∃ g, ∀ i, gate g i (f x i) := by
  have up : ∀ x, real x → x ∈ generate dict doc read := fun x e =>
    (exactRead dict doc read x).mpr (encloses x e)
  intro x r
  have pass := (tight G f w _ (fun y a => up y (licensed y a))).mpr tests gate clean x (up x r)
  apply Classical.byContradiction
  intro absent
  exact pass (fun g z => absent ⟨g,z⟩)

-- Boundary of source-only certification under observational indistinguishability.
theorem impossible {Z O : Type} (obs : Z → O) (truth : Z → Prop) (z t : Z)
    (same : obs z = obs t) (good : truth z) (bad : ¬ truth t) :
    ¬ ∃ classify : O → Prop, ∀ x, classify (obs x) ↔ truth x := by
  rintro ⟨c,h⟩
  have p := (h z).mpr good
  rw [same] at p
  exact bad ((h t).mp p)

-- A smaller domain can require more tests. Three independent binary axes suffice.
def single (x : Bool × Bool × Bool) :=
  x = (true,false,false) ∨ x = (false,true,false) ∨ x = (false,false,true)
def axis (x : Bool × Bool × Bool) (i : Option Bool) :=
  match i with
  | none => x.1
  | some false => x.2.1
  | some true => x.2.2
def ends (x : Bool × Bool × Bool) := x = (false,false,false) ∨ x = (true,true,true)

theorem twoCover : supported Unit axis ends (fun _ => True) := by
  intro x _ p
  let v := axis x (p ())
  refine ⟨(v,v,v),?_,?_⟩
  · show ends (v,v,v)
    cases v <;> simp [ends]
  · intro g
    cases g
    have a : ∀ j, axis (v,v,v) j = v := by
      intro j
      cases j with
      | none => rfl
      | some b => cases b <;> rfl
    exact a _

theorem threeRequired (w : Bool × Bool × Bool → Prop)
    (sub : ∀ x, w x → single x) (cov : supported Unit axis w single) :
    ∀ x, single x → w x := by
  have h : ∀ i, ∀ x, single x → axis x i = true → w x := by
    intro i x a e
    obtain ⟨y,b,q⟩ := cov x a (fun _ => i)
    have z := (q ()).trans e
    have t : ∀ j r s, single r → single s → axis r j = true → axis s j = true → r = s := by
      intro j r s hr hs er es
      rcases hr with rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl <;>
        cases j with
        | none => simp_all only [axis,Bool.false_eq_true]
        | some b => cases b <;> simp_all only [axis,Bool.false_eq_true]
    exact (t i y x (sub y b) a z e) ▸ b
  intro x a
  rcases a with rfl|rfl|rfl
  · exact h none _ (.inl rfl) rfl
  · exact h (some false) _ (.inr (.inl rfl)) rfl
  · exact h (some true) _ (.inr (.inr rfl)) rfl
end Handoff22

#print axioms Handoff22.tight
#print axioms Handoff22.fromText
#print axioms Handoff22.impossible
#print axioms Handoff22.twoCover
#print axioms Handoff22.threeRequired

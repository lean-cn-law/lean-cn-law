import Class57
namespace Local58

variable {W A K V : Type}

abbrev Env (A : Type) := A → Bool
def SameOn (xs : List A) (f g : Env A) := ∀ a ∈ xs, f a = g a
def Depends (xs : List A) (b : Env A → V) :=
  ∀ f g, SameOn xs f g → b f = b g
def Admitted (allow : A → Bool → Prop) (xs : List A) (f : Env A) :=
  ∀ a ∈ xs, allow a (f a)
def Legal (allow : A → Bool → Prop) (f : Env A) := ∀ a, allow a (f a)

theorem glue {allow : A → Bool → Prop} {base f g : Env A} {xs ys : List A}
    (b : Legal allow base) (l : Admitted allow xs f) (r : Admitted allow ys g)
    (over : ∀ a ∈ xs, a ∈ ys → f a = g a) :
    ∃ e, Legal allow e ∧ SameOn xs f e ∧ SameOn ys g e := by
  classical
  let e : Env A := fun a => if a ∈ xs then f a else if a ∈ ys then g a else base a
  refine ⟨e, ?_, ?_, ?_⟩
  · intro a
    by_cases h : a ∈ xs
    · simpa [e,h] using l a h
    · by_cases j : a ∈ ys
      · simpa [e,h,j] using r a j
      · simpa [e,h,j] using b a
  · intro a h
    simp [e,h]
  · intro a j
    by_cases h : a ∈ xs
    · simpa [e,h] using (over a h j).symm
    · simp [e,h,j]

def PairSafe (allow : A → Bool → Prop) (foot : W → List A)
    (key : W → K) (out : W → Env A → V) :=
  ∀ x y, key x = key y → ∀ f g, Admitted allow (foot x) f →
    Admitted allow (foot y) g →
    (∀ a ∈ foot x, a ∈ foot y → f a = g a) → out x f = out y g

-- The two rows must be jointly realizable in a single interpretation.
theorem pairIff {allow : A → Bool → Prop} {base : Env A} (b : Legal allow base)
    {foot : W → List A} {out : W → Env A → V}
    (dep : ∀ w, Depends (foot w) (out w)) (key : W → K) :
    PairSafe allow foot key out ↔
      ∀ e, Legal allow e → Class57.Stable key (fun w => out w e) := by
  constructor
  · intro h e he x y eq
    exact h x y eq e e (fun a _ => he a) (fun a _ => he a) (fun _ _ _ => rfl)
  · intro h x y eq f g l r over
    obtain ⟨e,he,hf,hg⟩ := glue b l r over
    exact (dep x _ _ hf).trans ((h e he x y eq).trans (dep y _ _ hg).symm)

-- Up to equality on the footprint, the tight possible profiles are exactly the projections.
def Realizes (law : Env A → Prop) (xs : List A) (f : Env A) :=
  ∃ e, law e ∧ SameOn xs f e

theorem projectionIff (law localOK : Env A → Prop) (xs : List A) :
    (∀ f, localOK f → Realizes law xs f) ↔
      (∀ p : Env A → Prop, Depends xs p → (∀ e, law e → p e) → ∀ f, localOK f → p f) := by
  constructor
  · intro cover p hp allok f h
    obtain ⟨e,m,q⟩ := cover f h
    exact (hp f e q).symm ▸ allok e m
  · intro h
    apply h (Realizes law xs)
    · intro u v eq
      apply propext
      constructor
      · rintro ⟨e,he,s⟩
        exact ⟨e,he,fun a ma => (eq a ma).symm.trans (s a ma)⟩
      · rintro ⟨e,he,s⟩
        exact ⟨e,he,fun a ma => (eq a ma).trans (s a ma)⟩
    · intro e he
      exact ⟨e,he,fun _ _ => rfl⟩

theorem productIff {allow : A → Bool → Prop} {base : Env A} (b : Legal allow base)
    (xs : List A) (u : Env A) : Realizes (Legal allow) xs u ↔ Admitted allow xs u := by
  constructor
  · rintro ⟨e,he,s⟩ a m
    rw [s a m]
    exact he a
  · intro adm
    obtain ⟨e,he,h,_⟩ := glue (ys:=[]) (g:=base) b adm (fun a _ => b a)
      (fun a _ j => by simp at j)
    exact ⟨e,he,h⟩

-- Restrictions between addresses need not be expressible as unary permissions.
def tied (u : Env Bool) := u false = u true
theorem correlated :
    (∀ a v, ∃ u, tied u ∧ u a = v) ∧ ¬ Realizes tied [false,true] id := by
  refine ⟨fun _ v => ⟨fun _ => v,rfl,rfl⟩, ?_⟩
  rintro ⟨e,h,s⟩
  have contra : false = true :=
    (s false (by simp)).trans (h.trans (s true (by simp)).symm)
  cases contra

def Shared (x : Bool) (u : Env Bool) := u (x && false)
def Split (x : Bool) (u : Env Bool) := u x
theorem pointwiseTrap :
    (∀ x v, (∃ u, Shared x u = v) ∧ (∃ u, Split x u = v)) ∧
    (∀ u, Class57.Stable (fun _ : Bool => ()) (fun w => Shared w u)) ∧
    ¬ (∀ u, Class57.Stable (fun _ : Bool => ()) (fun w => Split w u)) := by
  refine ⟨fun _ v => ⟨⟨fun _ => v,rfl⟩,⟨fun _ => v,rfl⟩⟩, ?_, ?_⟩
  · intro u x y _
    simp [Shared]
  · intro h
    have q : false = true := h id false true rfl
    cases q
end Local58
#print axioms Local58.glue
#print axioms Local58.pairIff
#print axioms Local58.projectionIff
#print axioms Local58.productIff
#print axioms Local58.correlated
#print axioms Local58.pointwiseTrap

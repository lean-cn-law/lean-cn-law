namespace Forest21
open Parse20 Compile20
variable {K F X : Type}

-- A key names a semantic decision, not a local token occurrence.
inductive Forest (K F : Type) where
  | leaf (f : F)
  | neg (a : Forest K F)
  | pair (op : Bin) (a b : Forest K F)
  | pick (key : K) (left right : Forest K F)

def resolve (s : K → Bool) : Forest K F → Expr F
  | .leaf f => .leaf f
  | .neg a => .neg (resolve s a)
  | .pair op a b => .pair op (resolve s a) (resolve s b)
  | .pick i a b => if s i then resolve s a else resolve s b

def keysOf : Forest K F → List K
  | .leaf _ => []
  | .neg a => keysOf a
  | .pair _ a b => keysOf a ++ keysOf b
  | .pick i a b => i :: (keysOf a ++ keysOf b)

theorem localKeys (s t : K → Bool) (a : Forest K F)
    (h : ∀ i ∈ keysOf a, s i = t i) : resolve s a = resolve t a := by
  induction a with
  | leaf _ => rfl
  | neg _ ih => exact congrArg Expr.neg (ih h)
  | pair op a b l r =>
    simp only [resolve,l (fun i p => h i (by simp [keysOf,p])),
      r (fun i p => h i (by simp [keysOf,p]))]
  | pick i a b l r =>
    simp only [resolve,h i (by simp [keysOf]),l (fun j p => h j (by simp [keysOf,p])),
      r (fun j p => h j (by simp [keysOf,p]))]

def put [DecidableEq K] (s : K → Bool) (i : K) (b : Bool) :=
  fun j => if j = i then b else s j

def tables [DecidableEq K] : List K → List (K → Bool)
  | [] => [fun _ => false]
  | i :: rest => (tables rest).flatMap (fun s => [put s i true,put s i false])

theorem represent [DecidableEq K] (ks : List K) (s : K → Bool) :
    ∃ t ∈ tables ks, ∀ i ∈ ks, t i = s i := by
  induction ks with
  | nil => exact ⟨fun _ => false,by simp [tables],fun _ p => by cases p⟩
  | cons i ks ih =>
    obtain ⟨t,p,h⟩ := ih
    refine ⟨put t i (s i),?_,?_⟩
    · rw [tables,List.mem_flatMap]
      exact ⟨t,p,by cases s i <;> simp⟩
    · intro j q
      by_cases e : j = i
      · simp [put,e]
      · simp [put,e,h j ((List.mem_cons.mp q).resolve_left e)]

def trace (a : Forest K F) (s : K → Bool) (v : X → F → Bool) :=
  fun x => eval (v x) (lower true (resolve s a))

theorem exactTraces [DecidableEq K] (a : Forest K F) (ks : List K)
    (admitRule : (K → Bool) → Prop)
    (allKeys : ∀ i ∈ keysOf a, i ∈ ks)
    (valid : ∀ s t, (∀ i ∈ ks, s i = t i) → admitRule s → admitRule t)
    (v : X → F → Bool) (out : X → Bool) :
    (∃ t ∈ tables ks, admitRule t ∧ trace a t v = out) ↔
    ∃ s, admitRule s ∧ ∀ x, out x = true ↔ means (v x) (resolve s a) := by
  constructor
  · rintro ⟨s,_,p,rfl⟩
    exact ⟨s,p,fun x => (dual (v x) (resolve s a)).1⟩
  · rintro ⟨s,p,z⟩
    obtain ⟨t,q,h⟩ := represent ks s
    refine ⟨t,q,valid s t (fun i r => (h i r).symm) p,?_⟩
    funext x
    unfold trace
    rw [localKeys t s a (fun i r => h i (allKeys i r))]
    have e := (dual (v x) (resolve s a)).1.trans (z x).symm
    exact Bool.eq_iff_iff.mpr e

-- Safe replacement for a declared observation only.
theorem substitute {A : Type} (D : X → Prop) (f g : X → A) :
    (∀ x, D x → f x = g x) ↔
    ∀ q : A → Prop, ∀ x, D x → (q (f x) ↔ q (g x)) := by
  constructor
  · intro h q x e
    rw [h x e]
  · exact fun h x d => (h (fun a => f x = a) x d).mp rfl

def switch : Forest Unit Bool := .pick () (.leaf true) (.leaf false)

theorem reuse (s : Unit → Bool) :
    ¬ means id (resolve s (.pair .conj switch (.neg switch))) := by
  simp only [resolve,means]
  exact fun h => h.2 h.1

theorem independent :
    means id (resolve (fun _ => true) switch) ∧
    means id (resolve (fun _ => false) (.neg switch)) :=
  ⟨rfl,by simp [switch,resolve,means]⟩
end Forest21

#print axioms Forest21.localKeys
#print axioms Forest21.represent
#print axioms Forest21.exactTraces
#print axioms Forest21.substitute
#print axioms Forest21.reuse
#print axioms Forest21.independent

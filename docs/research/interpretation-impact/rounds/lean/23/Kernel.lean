namespace Kernel23
variable {X Y P : Type}

def verified [DecidableEq Y] (y : Y) (xs : List (Bool × Y)) : Bool :=
  xs.any Prod.fst && xs.all (fun r => !r.1 || decide (r.2 = y))

theorem exact [DecidableEq Y] (y : Y) (xs : List (Bool × Y)) :
    verified y xs = true ↔ ∀ z, (true,z) ∈ xs ↔ z = y := by
  simp only [verified,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨a,b⟩,m,h⟩,k⟩ z
    change a = true at h
    subst a
    have eq : b = y := (k (true,b) m).resolve_left (by simp)
    constructor
    · exact fun n => (k (true,z) n).resolve_left (by simp)
    · intro u
      rw [u,← eq]
      exact m
  · intro h
    refine ⟨⟨(true,y),(h y).mpr rfl,rfl⟩,?_⟩
    rintro ⟨a,b⟩ m
    cases a with
    | false => exact .inl rfl
    | true => exact .inr ((h b).mp m)

-- Semantic extractor on a finite atlas of local predicates.
def clean (domain : List X) (p : X → Bool) (q : X → Bool) :=
  domain.all (fun x => !p x || q x)
def extract (domain : List X) (pool : List P) (fires : P → X → Bool)
    (q : X → Bool) :=
  pool.filter (fun p => clean domain (fires p) q)
def unionOf (ps : List P) (fires : P → X → Bool) (x : X) :=
  ps.any (fun p => fires p x)
theorem precise (domain : List X) (pool : List P) (fires : P → X → Bool) (q : X → Bool)
    (x : X) (h : x ∈ domain) :
    unionOf (extract domain pool fires q) fires x = true →
      q x = true := by
  intro k
  obtain ⟨p,m,e⟩ := List.any_eq_true.mp k
  have a := List.all_eq_true.mp (List.mem_filter.mp m).2 x h
  simpa [e] using a

theorem maximal (domain : List X) (pool : List P) (fires : P → X → Bool) (q : X → Bool)
    (r : List P) (sub : ∀ p ∈ r, p ∈ pool)
    (safe : ∀ x ∈ domain, unionOf r fires x = true → q x = true) :
    ∀ p ∈ r, p ∈ extract domain pool fires q := by
  intro p m
  refine List.mem_filter.mpr ⟨sub p m,List.all_eq_true.mpr ?_⟩
  intro x d
  cases h : fires p x with
  | false => rfl
  | true =>
    have a := safe x d (List.any_eq_true.mpr ⟨p,m,h⟩)
    simp [a]

theorem complete (domain : List X) (pool : List P) (fires : P → X → Bool) (q : X → Bool) :
    (∀ x ∈ domain, unionOf (extract domain pool fires q) fires x = q x) ↔
    ∃ r : List P, (∀ p ∈ r, p ∈ pool) ∧ ∀ x ∈ domain, unionOf r fires x = q x := by
  constructor
  · exact fun h => ⟨_,fun _ m => (List.mem_filter.mp m).1,h⟩
  · rintro ⟨r,s,e⟩ x d
    have f := maximal domain pool fires q r s (fun y a z => (e y a).symm.trans z)
    apply Bool.eq_iff_iff.mpr
    refine ⟨precise domain pool fires q x d,?_⟩
    intro b
    obtain ⟨p,m,u⟩ := List.any_eq_true.mp ((e x d).trans b)
    exact List.any_eq_true.mpr ⟨p,f p m,u⟩

theorem prune (ps small : List P) (fires : P → X → Bool) (D : X → Prop)
    (sub : ∀ p ∈ small, p ∈ ps)
    (dom : ∀ p ∈ ps, ∃ t ∈ small, ∀ x, D x → fires p x = true → fires t x = true)
    (x : X) (d : D x) :
    unionOf small fires x = unionOf ps fires x := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨p,m,q⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨p,sub p m,q⟩
  · intro h
    obtain ⟨p,m,q⟩ := List.any_eq_true.mp h
    obtain ⟨t,a,b⟩ := dom p m
    exact List.any_eq_true.mpr ⟨t,a,b x d q⟩

theorem enumerate (xs : List X) (all : ∀ x, x ∈ xs) (f : X → Bool)
    (ok : xs.all f = true) : ∀ x, f x = true :=
  fun x => List.all_eq_true.mp ok x (all x)
end Kernel23

#print axioms Kernel23.exact
#print axioms Kernel23.precise
#print axioms Kernel23.maximal
#print axioms Kernel23.complete
#print axioms Kernel23.prune
#print axioms Kernel23.enumerate

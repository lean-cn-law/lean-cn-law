import Std

namespace Identity60

universe u v

variable {A : Type u} {B : Type v}

/-- Every local check receives the very same assignment. -/
abbrev Check (A : Type u) := A → Bool

def Valid (rs : List (Check A)) (a : A) : Prop :=
  ∀ r ∈ rs, r a = true

def Feasible (rs : List (Check A)) : Prop :=
  ∃ a, Valid rs a

/-- The row type can differ from one table to the next. -/
def table [DecidableEq B] (view : A → B) (rows : List B) : Check A :=
  fun a => decide (view a ∈ rows)

theorem tableSpec [DecidableEq B] (view : A → B) (rows : List B) (a : A) :
    table view rows a = true ↔ view a ∈ rows := by
  simp [table]

theorem validCons (r : Check A) (rs : List (Check A)) (a : A) :
    Valid (r :: rs) a ↔ r a = true ∧ Valid rs a := by
  simp [Valid]

theorem validTwo (r s : Check A) (a : A) :
    Valid [r, s] a ↔ r a = true ∧ s a = true := by
  simp [Valid]

theorem validAppend (xs ys : List (Check A)) (a : A) :
    Valid (xs ++ ys) a ↔ Valid xs a ∧ Valid ys a := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append.mpr (Or.inl hr)),
      fun r hr => h r (List.mem_append.mpr (Or.inr hr))⟩
  · rintro ⟨hx, hy⟩ r hr
    rcases List.mem_append.mp hr with h | h
    · exact hx r h
    · exact hy r h

def enumerate (pool : List A) (rs : List (Check A)) : List A :=
  pool.filter (fun a => rs.all (fun r => r a))

theorem enumerateSpec (pool : List A) (rs : List (Check A)) (a : A) :
    a ∈ enumerate pool rs ↔ a ∈ pool ∧ Valid rs a := by
  simp only [enumerate, List.mem_filter, List.all_eq_true, Valid]

theorem enumerateSound (pool : List A) (rs : List (Check A)) (a : A)
    (h : a ∈ enumerate pool rs) : Valid rs a :=
  ((enumerateSpec pool rs a).mp h).2

theorem enumerateComplete (pool : List A) (rs : List (Check A)) (a : A)
    (ha : a ∈ pool) (h : Valid rs a) : a ∈ enumerate pool rs :=
  (enumerateSpec pool rs a).mpr ⟨ha, h⟩

theorem enumerateExact (pool : List A) (rs : List (Check A))
    (cover : ∀ a, Valid rs a → a ∈ pool) (a : A) :
    a ∈ enumerate pool rs ↔ Valid rs a :=
  ⟨enumerateSound pool rs a, fun h => enumerateComplete pool rs a (cover a h) h⟩

/- A sparse natural join. A table is a disjunction of rows. A row is a
   conjunction of field equalities. Missing fields are unconstrained. -/

variable {K : Type u} {V : Type v}

abbrev Row (K : Type u) (V : Type v) := List (K × V)
abbrev Relation (K : Type u) (V : Type v) := List (Row K V)

def Matches (row : Row K V) (a : K → V) : Prop :=
  ∀ p ∈ row, a p.1 = p.2

def agrees [DecidableEq V] (row : Row K V) (a : K → V) : Bool :=
  row.all (fun p => decide (a p.1 = p.2))

def localCheck [DecidableEq V] (t : Relation K V) : Check (K → V) :=
  fun a => t.any (fun row => agrees row a)

theorem agreesSpec [DecidableEq V] (row : Row K V) (a : K → V) :
    agrees row a = true ↔ Matches row a := by
  simp [agrees, List.all_eq_true, Matches]

theorem localSpec [DecidableEq V] (t : Relation K V) (a : K → V) :
    localCheck t a = true ↔ ∃ row ∈ t, Matches row a := by
  simp only [localCheck, List.any_eq_true, agreesSpec]

theorem matchesAppend (x y : Row K V) (a : K → V) :
    Matches (x ++ y) a ↔ Matches x a ∧ Matches y a := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append.mpr (Or.inl hp)),
      fun p hp => h p (List.mem_append.mpr (Or.inr hp))⟩
  · rintro ⟨hx, hy⟩ p hp
    rcases List.mem_append.mp hp with h | h
    · exact hx p h
    · exact hy p h

/-- A concrete completion. Only absent keys use the supplied default. -/
def fill [DecidableEq K] (base : K → V) : Row K V → K → V
  | [], k => base k
  | p :: ps, k => if k = p.1 then p.2 else fill base ps k

theorem fillAgrees [DecidableEq K] (base : K → V) (row : Row K V) (a : K → V)
    (h : Matches row a) (p : K × V) (hp : p ∈ row) :
    fill base row p.1 = a p.1 := by
  revert h hp
  induction row with
  | nil =>
    intro _ hp
    cases hp
  | cons q qs ih =>
    intro h hp
    have head : a q.1 = q.2 := h q (by simp)
    have tail : Matches qs a := fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    by_cases same : p.1 = q.1
    · rw [fill, ite_eq_left same, same, head]
    · rw [fill, ite_eq_right same]
      rcases List.mem_cons.mp hp with eq | rest
      · exact False.elim (same (congrArg Prod.fst eq))
      · exact ih tail rest

theorem fillMatches [DecidableEq K] (base : K → V) (row : Row K V) (a : K → V)
    (h : Matches row a) : Matches row (fill base row) := by
  intro p hp
  exact (fillAgrees base row a h p hp).trans (h p hp)

/-- Choose one row per table and retain every equality, including repeats. -/
def selections : List (Relation K V) → List (Row K V)
  | [] => [[]]
  | t :: ts =>
    let tail := selections ts
    t.flatMap (fun x => tail.map (fun y => x ++ y))

theorem selectionsSpec [DecidableEq V] (ts : List (Relation K V)) (a : K → V) :
    (∃ row ∈ selections ts, Matches row a) ↔ Valid (ts.map localCheck) a := by
  induction ts with
  | nil => simp [selections, Matches, Valid]
  | cons t ts ih =>
    rw [List.map_cons, validCons, localSpec, ← ih]
    constructor
    · rintro ⟨row, hr, hm⟩
      rw [selections] at hr
      obtain ⟨x, hx, hr'⟩ := List.mem_flatMap.mp hr
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp hr'
      subst row
      obtain ⟨mx, my⟩ := (matchesAppend x y a).mp hm
      exact ⟨⟨x, hx, mx⟩, ⟨y, hy, my⟩⟩
    · rintro ⟨⟨x, hx, mx⟩, ⟨y, hy, my⟩⟩
      refine ⟨x ++ y, ?_, (matchesAppend x y a).mpr ⟨mx, my⟩⟩
      rw [selections]
      exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

def joinRows [DecidableEq K] [DecidableEq V] (base : K → V)
    (ts : List (Relation K V)) : List (Row K V) :=
  (selections ts).filter (fun row => agrees row (fill base row))

theorem joinSpec [DecidableEq K] [DecidableEq V] (base : K → V)
    (ts : List (Relation K V)) (a : K → V) :
    (∃ row ∈ joinRows base ts, Matches row a) ↔ Valid (ts.map localCheck) a := by
  unfold joinRows
  rw [← selectionsSpec]
  constructor
  · rintro ⟨row, hr, hm⟩
    exact ⟨row, (List.mem_filter.mp hr).1, hm⟩
  · rintro ⟨row, hr, hm⟩
    refine ⟨row, List.mem_filter.mpr ⟨hr, ?_⟩, hm⟩
    exact (agreesSpec row (fill base row)).mpr (fillMatches base row a hm)

theorem joinSound [DecidableEq K] [DecidableEq V] (base : K → V)
    (ts : List (Relation K V)) (row : Row K V) (hr : row ∈ joinRows base ts) :
    Matches row (fill base row) ∧ Valid (ts.map localCheck) (fill base row) := by
  unfold joinRows at hr
  have hm := (agreesSpec row (fill base row)).mp (List.mem_filter.mp hr).2
  exact ⟨hm, (joinSpec base ts (fill base row)).mp ⟨row, hr, hm⟩⟩

theorem joinComplete [DecidableEq K] [DecidableEq V] (base : K → V)
    (ts : List (Relation K V)) (a : K → V) (h : Valid (ts.map localCheck) a) :
    ∃ row ∈ joinRows base ts, Matches row a :=
  (joinSpec base ts a).mpr h

theorem joinFeasible [DecidableEq K] [DecidableEq V] (base : K → V)
    (ts : List (Relation K V)) :
    (∃ row, row ∈ joinRows base ts) ↔ Feasible (ts.map localCheck) := by
  constructor
  · rintro ⟨row, hr⟩
    exact ⟨fill base row, (joinSound base ts row hr).2⟩
  · rintro ⟨a, h⟩
    obtain ⟨row, hr, _⟩ := joinComplete base ts a h
    exact ⟨row, hr⟩

/- Forgetting a key on just one side of a join. -/

def projected [DecidableEq B] (f : A → B) (ys : List A) : Check A :=
  table f (ys.map f)

theorem projectedSpec [DecidableEq B] (f : A → B) (ys : List A) (a : A) :
    projected f ys a = true ↔ ∃ b ∈ ys, f b = f a := by
  unfold projected
  rw [tableSpec, List.mem_map]

theorem projectionPreserves [DecidableEq A] [DecidableEq B]
    (f : A → B) (ys : List A) (a : A) (ha : table id ys a = true) :
    projected f ys a = true :=
  (projectedSpec f ys a).mpr ⟨a, (tableSpec id ys a).mp ha, rfl⟩

theorem validOne (r : Check A) (a : A) : Valid [r] a ↔ r a = true := by
  simp [Valid]

theorem projectionOne [DecidableEq A] [DecidableEq B] (f : A → B) (ys : List A) :
    Feasible [projected f ys] ↔ Feasible [table id ys] := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, _⟩ := (projectedSpec f ys a).mp ((validOne _ a).mp ha)
    exact ⟨b, (validOne _ b).mpr ((tableSpec id ys b).mpr hb)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (validOne _ a).mpr (projectionPreserves f ys a ((validOne _ a).mp ha))⟩

theorem projectionCollision [DecidableEq A] [DecidableEq B] (f : A → B)
    (x y : A) (hne : x ≠ y) (he : f x = f y) :
    Feasible [table id [x], projected f [y]] ∧
    ¬ Feasible [table id [x], table id [y]] := by
  constructor
  · refine ⟨x, (validTwo _ _ x).mpr ⟨?_, ?_⟩⟩
    · exact (tableSpec id [x] x).mpr (by simp)
    · exact (projectedSpec f [y] x).mpr ⟨y, by simp, he.symm⟩
  · rintro ⟨a, ha⟩
    obtain ⟨hx, hy⟩ := (validTwo _ _ a).mp ha
    have ax : a = x := by simpa using (tableSpec id [x] a).mp hx
    have ay : a = y := by simpa using (tableSpec id [y] a).mp hy
    exact hne (ax.symm.trans ay)

theorem projectionSafeIff [DecidableEq A] [DecidableEq B] (f : A → B) :
    (∀ xs ys : List A, Feasible [table id xs, projected f ys] →
      Feasible [table id xs, table id ys]) ↔
    (∀ x y : A, f x = f y → x = y) := by
  constructor
  · intro safe x y he
    by_cases same : x = y
    · exact same
    · obtain ⟨loose, impossible⟩ := projectionCollision f x y same he
      exact False.elim (impossible (safe [x] [y] loose))
  · rintro inj xs ys ⟨a, ha⟩
    obtain ⟨hx, hy⟩ := (validTwo _ _ a).mp ha
    obtain ⟨b, hb, he⟩ := (projectedSpec f ys a).mp hy
    have eq : b = a := inj b a he
    subst b
    exact ⟨a, (validTwo _ _ a).mpr ⟨hx, (tableSpec id ys a).mpr hb⟩⟩

theorem versionCollision :
    Feasible [table id [((), false)], projected Prod.fst [((), true)]] ∧
    ¬ Feasible [table id [((), false)], table id [((), true)]] :=
  projectionCollision Prod.fst ((), false) ((), true) (by decide) rfl

theorem versionRun :
    joinRows (fun _ : Unit => false) [[[((), false)]], [[((), true)]]] = [] ∧
    joinRows (fun _ : Unit => false) [[[((), false)]], [[]]] = [[((), false)]] := by
  decide

/- Pairwise intersections. The diagonal requires every single check to be
   satisfiable, even if the input has only one check. -/

def PairwiseOverlap (rs : List (Check A)) : Prop :=
  ∀ r ∈ rs, ∀ s ∈ rs, ∃ a, r a = true ∧ s a = true

theorem feasiblePairs (rs : List (Check A)) (h : Feasible rs) :
    PairwiseOverlap rs := by
  obtain ⟨a, ha⟩ := h
  exact fun r hr s hs => ⟨a, ha r hr, ha s hs⟩

theorem pairSmall (seed : A) (rs : List (Check A)) (hp : PairwiseOverlap rs)
    (hlen : rs.length ≤ 2) : Feasible rs := by
  cases rs with
  | nil => exact ⟨seed, by simp [Valid]⟩
  | cons r rest =>
    cases rest with
    | nil =>
      obtain ⟨a, h, _⟩ := hp r (by simp) r (by simp)
      exact ⟨a, (validOne r a).mpr h⟩
    | cons s extra =>
      cases extra with
      | nil =>
        obtain ⟨a, h, g⟩ := hp r (by simp) s (by simp)
        exact ⟨a, (validTwo r s a).mpr ⟨h, g⟩⟩
      | cons t ts =>
        have h0 : (t :: ts).length ≤ 0 :=
          Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hlen)
        exact False.elim (Nat.not_succ_le_zero ts.length h0)

theorem failedAt (rs : List (Check A)) (a : A) (h : ¬ Valid rs a) :
    ∃ r ∈ rs, r a ≠ true := by
  induction rs with
  | nil => exact False.elim (h (by simp [Valid]))
  | cons r rs ih =>
    by_cases ok : r a = true
    · obtain ⟨s, hs, bad⟩ := ih (fun v => h ((validCons r rs a).mpr ⟨ok, v⟩))
      exact ⟨s, List.mem_cons.mpr (Or.inr hs), bad⟩
    · exact ⟨r, by simp, ok⟩

def Live (rs : List (Check A)) (a : A) : Prop :=
  ∃ r ∈ rs, r a = true

theorem pairNeedsAlternatives (rs : List (Check A)) (hp : PairwiseOverlap rs)
    (hn : ¬ Feasible rs) (r : Check A) (hr : r ∈ rs) :
    ∃ a b : A, r a = true ∧ r b = true ∧ a ≠ b := by
  obtain ⟨a, ha, _⟩ := hp r hr r hr
  obtain ⟨s, hs, bad⟩ := failedAt rs a (fun h => hn ⟨a, h⟩)
  obtain ⟨b, hb, hb'⟩ := hp r hr s hs
  exact ⟨b, a, hb, ha, fun e => bad (e ▸ hb')⟩

theorem pairNeedsThree (seed : A) (rs : List (Check A)) (hp : PairwiseOverlap rs)
    (hn : ¬ Feasible rs) :
    ∃ x y z : A, Live rs x ∧ Live rs y ∧ Live rs z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have third : ∀ a b : A, ∃ c : A, Live rs c ∧ c ≠ a ∧ c ≠ b := by
    intro a b
    obtain ⟨r, hr, badA⟩ := failedAt rs a (fun h => hn ⟨a, h⟩)
    obtain ⟨s, hs, badB⟩ := failedAt rs b (fun h => hn ⟨b, h⟩)
    obtain ⟨c, hc, hc'⟩ := hp r hr s hs
    exact ⟨c, ⟨r, hr, hc⟩, fun e => badA (e ▸ hc), fun e => badB (e ▸ hc')⟩
  obtain ⟨x, lx, _, _⟩ := third seed seed
  obtain ⟨y, ly, yx, _⟩ := third x x
  obtain ⟨z, lz, zx, zy⟩ := third x y
  exact ⟨z, y, x, lz, ly, lx, zy, zx, yx⟩

def ab : Check (Option Bool) := table id [none, some false]
def bc : Check (Option Bool) := table id [some false, some true]
def ac : Check (Option Bool) := table id [none, some true]
def triangle : List (Check (Option Bool)) := [ab, bc, ac]

theorem trianglePairs : PairwiseOverlap triangle := by
  intro r hr s hs
  simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at hr hs
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨some false, rfl, rfl⟩
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨some false, rfl, rfl⟩
  · exact ⟨some false, rfl, rfl⟩
  · exact ⟨some true, rfl, rfl⟩
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨some true, rfl, rfl⟩
  · exact ⟨none, rfl, rfl⟩

theorem triangleRun :
    enumerate [none, some false, some true] triangle = [] := by
  decide

theorem triangleImpossible : ¬ Feasible triangle := by
  rintro ⟨a, ha⟩
  have mem : a ∈ [none, some false, some true] := by
    cases a with
    | none => simp
    | some b => cases b <;> simp
  have hit := enumerateComplete _ triangle a mem ha
  rw [triangleRun] at hit
  cases hit

end Identity60

#print axioms Identity60.tableSpec
#print axioms Identity60.validCons
#print axioms Identity60.validTwo
#print axioms Identity60.validAppend
#print axioms Identity60.enumerateSpec
#print axioms Identity60.enumerateSound
#print axioms Identity60.enumerateComplete
#print axioms Identity60.enumerateExact
#print axioms Identity60.agreesSpec
#print axioms Identity60.localSpec
#print axioms Identity60.matchesAppend
#print axioms Identity60.fillAgrees
#print axioms Identity60.fillMatches
#print axioms Identity60.selectionsSpec
#print axioms Identity60.joinSpec
#print axioms Identity60.joinSound
#print axioms Identity60.joinComplete
#print axioms Identity60.joinFeasible
#print axioms Identity60.projectedSpec
#print axioms Identity60.projectionPreserves
#print axioms Identity60.validOne
#print axioms Identity60.projectionOne
#print axioms Identity60.projectionCollision
#print axioms Identity60.projectionSafeIff
#print axioms Identity60.versionCollision
#print axioms Identity60.versionRun
#print axioms Identity60.feasiblePairs
#print axioms Identity60.pairSmall
#print axioms Identity60.failedAt
#print axioms Identity60.pairNeedsAlternatives
#print axioms Identity60.pairNeedsThree
#print axioms Identity60.trianglePairs
#print axioms Identity60.triangleRun
#print axioms Identity60.triangleImpossible

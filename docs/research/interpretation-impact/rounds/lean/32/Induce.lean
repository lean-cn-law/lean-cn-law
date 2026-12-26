namespace Induce32
inductive Tree (K V : Type) where
  | leaf (cat : K) (datum : V)
  | fork (cat : K) (left right : Tree K V)
  deriving DecidableEq, Repr
inductive Rule (K V : Type) where
  | lex (cat : K) (datum : V)
  | join (out a b : K)
  deriving DecidableEq, Repr
variable {K V : Type}
abbrev T := Tree K V
abbrev R := Rule K V
def cat : Tree K V → K
  | .leaf k _ | .fork k _ _ => k
def top : Tree K V → Rule K V
  | .leaf k v => .lex k v
  | .fork k a b => .join k (cat a) (cat b)
def pieces : Tree K V → List (Tree K V)
  | .leaf k v => [.leaf k v]
  | .fork k a b => .fork k a b :: (pieces a ++ pieces b)
def learn (samples : List (Tree K V)) :=
  (samples.flatMap pieces).map top

def run (g : Rule K V → Prop) (t : Tree K V) := ∀ u ∈ pieces t, g (top u)
def read (D : Tree K V → Prop) (r : Rule K V) := ∃ t, D t ∧ top t = r
def down (D : Tree K V → Prop) := ∀ t, D t → ∀ u ∈ pieces t, D u
def mix (D : Tree K V → Prop) :=
  ∀ k a b x y, D (.fork k a b) → D x → D y → cat a = cat x → cat b = cat y →
    D (.fork k x y)

theorem self (t : Tree K V) : t ∈ pieces t := by cases t <;> simp [pieces]
theorem transitive (t u v : Tree K V) (m : u ∈ pieces t) (p : v ∈ pieces u) :
    v ∈ pieces t := by
  induction t with
  | leaf k w =>
    have e : u = Tree.leaf k w := List.mem_singleton.mp m
    exact e ▸ p
  | fork k a b i j =>
    simp only [pieces,List.mem_cons,List.mem_append] at m ⊢
    rcases m with e|l|r
    · rw [e] at p
      simpa only [pieces,List.mem_cons,List.mem_append] using p
    · exact Or.inr (Or.inl (i l))
    · exact Or.inr (Or.inr (j r))

theorem sample (xs : List (Tree K V)) (r : Rule K V) :
    r ∈ learn xs ↔ read (fun t => t ∈ xs.flatMap pieces) r := by
  exact List.mem_map
theorem least (xs : List (Tree K V)) (g : Rule K V → Prop) :
    (∀ t ∈ xs, run g t) ↔ ∀ r ∈ learn xs, g r := by
  constructor
  · intro h r m
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp m
    obtain ⟨t,a,b⟩ := List.mem_flatMap.mp v
    exact h t a u b
  · intro h t a u b
    exact h _ (List.mem_map.mpr ⟨u,List.mem_flatMap.mpr ⟨t,a,b⟩,rfl⟩)
theorem runDown (g : Rule K V → Prop) : down (run g) :=
  fun t h u m v p => h v (transitive t u v m p)
theorem runMix (g : Rule K V → Prop) : mix (run g) := by
  intro k a b x y t l r e f u m
  rcases List.mem_cons.mp m with h|h
  · rw [h]
    have w := t _ (self _)
    simpa only [top,e,f] using w
  · exact (List.mem_append.mp h).elim (l u) (r u)

theorem representable (D : Tree K V → Prop) :
    (∃ g, ∀ t, run g t ↔ D t) ↔ down D ∧ mix D := by
  constructor
  · rintro ⟨g,h⟩
    have e : run g = D := funext (fun t => propext (h t))
    rw [← e]
    exact ⟨runDown g,runMix g⟩
  · rintro ⟨a,b⟩
    refine ⟨read D,fun t => ⟨?_,fun h u m => ⟨u,a t h u m,rfl⟩⟩⟩
    induction t with
    | leaf k v =>
      intro h
      obtain ⟨u,w,e⟩ := h _ (self _)
      cases u with
      | leaf i y => cases e; exact w
      | fork => cases e
    | fork k x y i j =>
      intro h
      have l := i (runDown _ _ h x (List.mem_cons_of_mem _ (List.mem_append_left _ (self x))))
      have r := j (runDown _ _ h y (List.mem_cons_of_mem _ (List.mem_append_right _ (self y))))
      obtain ⟨u,w,e⟩ := h _ (self _)
      cases u with
      | leaf => cases e
      | fork z c d =>
        simp only [top,Rule.join.injEq] at e
        obtain ⟨rfl,p,q⟩ := e
        exact b z c d x y w l r p q

theorem trainingExact (D : Tree K V → Prop) (xs : List (Tree K V))
    (clean : ∀ t ∈ xs, D t) :
    (∀ t, run (fun r => r ∈ learn xs) t ↔ D t) ↔
      down D ∧ mix D ∧ (∀ t, D t → top t ∈ learn xs) := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := (representable D).mp ⟨_,h⟩
    exact ⟨a,b,fun t m => (h t).mpr m t (self t)⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨g,p⟩ := (representable D).mpr ⟨a,b⟩
    have sub := (least xs g).mp (fun t m => (p t).mpr (clean t m))
    exact fun t => ⟨fun h => (p t).mp (fun u m => sub _ (h u m)),
      fun d u m => c u (a t d u m)⟩

-- Two attested witnesses collapse to the same category. Mixed provenance is new.
def exampleTree (x y : Bool) : Tree Unit Bool := .fork () (.leaf () x) (.leaf () y)
def diagonal := [exampleTree false false,exampleTree true true]
theorem invented : run (fun r => r ∈ learn diagonal) (exampleTree false true) ∧
    exampleTree false true ∉ diagonal.flatMap pieces := by
  simp [run,learn,diagonal,exampleTree,pieces,top,cat]
end Induce32

#print axioms Induce32.self
#print axioms Induce32.transitive
#print axioms Induce32.sample
#print axioms Induce32.least
#print axioms Induce32.runDown
#print axioms Induce32.runMix
#print axioms Induce32.representable
#print axioms Induce32.trainingExact
#print axioms Induce32.invented

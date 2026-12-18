import Init
namespace Flow
variable {N : Type}

structure Graph (N : Type) where
  seed : N → Prop
  edge : N → N → Prop
  rank : N → Nat
  up : ∀ i j, edge i j → rank i < rank j

variable (g : Graph N)
def enabled (d : N → Prop) (j : N) :=
  g.seed j ∨ ∃ i, g.edge i j ∧ d i
def legal (d : N → Prop) := ∀ j, d j → enabled g d j
def below (s t : N → Prop) := ∀ j, s j → t j
def silent (s d : N → Prop) := ∀ j, s j → ¬d j

-- A trace of possible change which avoids all certified-stable vertices.
inductive Path (g : Graph N) (s : N → Prop) : N → Prop where
  | start (j : N) : g.seed j → ¬s j → Path g s j
  | step (i j : N) : Path g s i → g.edge i j → ¬s j → Path g s j

theorem pathSilent (s : N → Prop) : silent s (Path g s) := by
  intro j hj p
  cases p with
  | start _ _ ns => exact ns hj
  | step _ _ _ _ ns => exact ns hj

theorem pathLegal (s : N → Prop) : legal g (Path g s) := by
  intro j p
  cases p with
  | start _ h _ => exact .inl h
  | step i _ u e _ => exact .inr ⟨i,e,u⟩

theorem upper (s d : N → Prop) (ok : legal g d) (clear : silent s d) :
    below d (Path g s) := by
  have aux (n : Nat) : ∀ j, g.rank j < n → d j → Path g s j := by
    induction n with
    | zero => intro j h; omega
    | succ n ih =>
      intro j hj dj
      have ns : ¬s j := fun z => clear j z dj
      rcases ok j dj with a | ⟨i,e,di⟩
      · exact .start j a ns
      · have := g.up i j e
        exact .step i j (ih i (by omega) di) e ns
  exact fun j => aux (g.rank j+1) j (Nat.lt_succ_self _)

-- With only the local contract available, no smaller set works uniformly.
theorem exactMay (s : N → Prop) (j : N) :
    Path g s j ↔ ∃ d, legal g d ∧ silent s d ∧ d j := by
  exact ⟨fun h => ⟨_,pathLegal g s,pathSilent g s,h⟩,
    fun ⟨d,a,b,c⟩ => upper g s d a b j c⟩

theorem leastScope (s t : N → Prop) :
    (∀ d, legal g d → silent s d → below d t) ↔ below (Path g s) t := by
  constructor
  · intro h
    exact h _ (pathLegal g s) (pathSilent g s)
  · intro h d a b j dj
    exact h j (upper g s d a b j dj)

-- An observation port can be a result, ground, edition or proof lineage.
-- Dependency union must cover all inputs used by the new computation.
theorem derive {Y : Type} (old new : N → Y)
    (locality : ∀ j, ¬g.seed j → (∀ i, g.edge i j → old i = new i) → old j = new j) :
    legal g (fun j => old j ≠ new j) := by
  intro j h
  apply Classical.byContradiction
  intro no
  apply h
  apply locality j (fun s => no (.inl s))
  intro i e
  exact Classical.byContradiction (fun ne => no (.inr ⟨i,e,ne⟩))

-- Exact write set for an identity-preserving, fully materialized cache.
theorem writeIff {Y : Type} (old new : N → Y) (s : N → Prop) :
    (∃ write : N → Y, (∀ j, ¬s j → write j = old j) ∧ (∀ j, write j = new j)) ↔
      below (fun j => old j ≠ new j) s := by
  constructor
  · rintro ⟨w,untouched,correct⟩ j h
    exact Classical.byContradiction (fun ns => h ((untouched j ns).symm.trans (correct j)))
  · intro h
    exact ⟨new,fun j ns => Eq.symm (Classical.byContradiction (fun ne => ns (h j ne))), fun _ => rfl⟩

-- To certify no change at any requested output, it is exactly necessary
-- to meet every seed-to-target path if all observed answers are "unchanged".
def cert (goal s : N → Prop) :=
  ∀ d, legal g d → silent s d → silent goal d

theorem cut (goal s : N → Prop) :
    cert g goal s ↔ silent goal (Path g s) := by
  constructor
  · intro h
    exact h _ (pathLegal g s) (pathSilent g s)
  · intro blocked d ok stable j query dj
    exact blocked j query (upper g s d ok stable j dj)

-- Online, only lower layers can have been observed when resolving j.
def online (d tests : N → Prop) :=
  ∀ j, ¬tests j → ∀ e, legal g e →
    (∀ i, g.rank i < g.rank j → tests i → (e i ↔ d i)) → (e j ↔ d j)

-- Preserve all earlier answers, set this one to the prescribed value, and
-- kill all unrelated same-level and later changes. This is a legal completion.
def alter (d : N → Prop) (j : N) (b : Prop) (i : N) :=
  (g.rank i < g.rank j ∧ d i) ∨ (i = j ∧ b)
theorem alterEarly (d : N → Prop) (j : N) (b : Prop) (i : N)
    (h : g.rank i < g.rank j) : alter g d j b i ↔ d i := by
  have ne : i ≠ j := by intro e; subst i; omega
  simp [alter,h,ne]

theorem alterValid (d : N → Prop) (j : N) (b : Prop)
    (hd : legal g d) (can : enabled g d j) : legal g (alter g d j b) := by
  intro k hk
  have support : enabled g d k ∧ g.rank k ≤ g.rank j := by
    rcases hk with ⟨u,v⟩ | ⟨rfl,_⟩
    · exact ⟨hd k v,Nat.le_of_lt u⟩
    · exact ⟨can,Nat.le_refl _⟩
  rcases support with ⟨h|⟨i,e,di⟩,le⟩
  · exact .inl h
  · exact .inr ⟨i,e,.inl ⟨Nat.lt_of_lt_of_le (g.up _ _ e) le,di⟩⟩

theorem minOnline (d tests : N → Prop) (hd : legal g d) :
    online g d tests ↔ below (enabled g d) tests := by
  constructor
  · intro h j can
    apply Classical.byContradiction
    intro skip
    have force (b : Prop) : b ↔ d j := by
      have hh := h j skip _ (alterValid g d j b hd can)
        (fun i lt _ => alterEarly g d j b i lt)
      simpa [alter] using hh
    exact (force False).mpr ((force True).mp trivial)
  · intro includeAll j skip e he prev
    have no : ¬ enabled g d j := fun c => skip (includeAll j c)
    have nd : ¬d j := fun u => no (hd j u)
    have ne : ¬e j := by
      intro ej
      rcases he j ej with h|⟨i,edge,ei⟩
      · exact no (.inl h)
      · have agree (n : Nat) : ∀ a, g.rank a < n → g.rank a < g.rank j → e a → d a := by
          induction n with
          | zero => intro a low; omega
          | succ n ih =>
            intro a low lt ea
            by_cases t : tests a
            · exact (prev a lt t).mp ea
            · exfalso
              apply t
              apply includeAll a
              rcases he a ea with s|⟨b,ab,eb⟩
              · exact .inl s
              · have := g.up b a ab
                exact .inr ⟨b,ab,ih b (by omega) (by omega) eb⟩
        exact no (.inr ⟨i,edge,agree _ i (g.up i j edge) (g.up i j edge) ei⟩)
    exact ⟨fun x => (ne x).elim,fun x => (nd x).elim⟩
end Flow

#print axioms Flow.pathSilent
#print axioms Flow.pathLegal
#print axioms Flow.upper
#print axioms Flow.exactMay
#print axioms Flow.leastScope
#print axioms Flow.derive
#print axioms Flow.writeIff
#print axioms Flow.cut
#print axioms Flow.alterEarly
#print axioms Flow.alterValid
#print axioms Flow.minOnline

import Init
namespace Realizable
variable {S I : Type}
abbrev Req (I S : Type) := I → S → Prop
def live (needs : Req I S) (available : S → Prop) (i : I) : Prop :=
  ∀ s, needs i s → available s

def must (needs : Req I S) (yes : I → Prop) (s : S) : Prop :=
  ∃ i, yes i ∧ needs i s

def forced (needs : Req I S) (yes : I → Prop) : I → Prop :=
  live needs (must needs yes)

def conforms (needs : Req I S) (yes no : I → Prop) (available : S → Prop) : Prop :=
  (∀ i, yes i → live needs available i) ∧ (∀ i, no i → ¬live needs available i)

def sub (a b : S → Prop) := ∀ s, a s → b s

theorem minimal (needs : Req I S) (yes : I → Prop) (a : S → Prop) :
    (∀ i, yes i → live needs a i) ↔ sub (must needs yes) a := by
  constructor
  · rintro h s ⟨i,hi,hs⟩
    exact h i hi s hs
  · intro h i hi s hs
    exact h s ⟨i,hi,hs⟩

theorem kept (needs : Req I S) (yes : I → Prop) :
    ∀ i, yes i → forced needs yes i :=
  (minimal needs yes _).mpr (fun _ x => x)

theorem forcedIff (needs : Req I S) (yes : I → Prop) (j : I) :
    forced needs yes j ↔ ∀ a, (∀ i, yes i → live needs a i) → live needs a j := by
  constructor
  · exact fun h a pos s hs => (minimal _ _ _).mp pos s (h s hs)
  · exact fun h => h _ (kept needs yes)

theorem closed (needs : Req I S) (yes : I → Prop) :
    forced needs (forced needs yes) = forced needs yes := by
  funext i
  apply propext
  exact ⟨fun h => (forcedIff _ _ _).mp h _ (fun _ p => p),kept _ _ _⟩

-- A cap may encode unavailable sources or a conflict veto, but it must be
-- downward closed on *available* sources. Positive requirements use 'must'.
def downward (cap : (S → Prop) → Prop) : Prop := ∀ a b, sub a b → cap b → cap a

theorem feasible (needs : Req I S) (yes no : I → Prop)
    (cap : (S → Prop) → Prop) (mono : downward cap) :
    (∃ a, cap a ∧ conforms needs yes no a) ↔
      cap (must needs yes) ∧ ∀ j, no j → ¬ forced needs yes j := by
  constructor
  · rintro ⟨a,ok,pos,neg⟩
    exact ⟨mono _ a ((minimal _ _ _).mp pos) ok,
      fun i ni h => neg i ni ((forcedIff _ _ _).mp h a pos)⟩
  · exact fun h => ⟨_,h.1,kept _ _,h.2⟩

theorem fullPattern (needs : Req I S) (yes : I → Prop) :
    (∃ a, ∀ i, live needs a i ↔ yes i) ↔ forced needs yes = yes := by
  constructor
  · rintro ⟨a,h⟩
    funext j
    apply propext
    exact ⟨fun f => (h j).mp ((forcedIff _ _ _).mp f a (fun i => (h i).mpr)),kept _ _ _⟩
  · exact fun h => ⟨must needs yes,fun i => Iff.of_eq (congrFun h i)⟩

theorem freedom (needs : Req I S) :
    (∀ yes : I → Prop, ∃ a, ∀ i, live needs a i ↔ yes i) ↔
      ∀ i, ∃ s, needs i s ∧ ∀ j, j ≠ i → ¬ needs j s := by
  constructor
  · intro all i
    obtain ⟨a,h⟩ := all (fun j => j ≠ i)
    apply Classical.byContradiction
    intro no
    apply ((h i).mp ?_) rfl
    intro s hs
    apply Classical.byContradiction
    intro absent
    exact no ⟨s,hs,fun j ne hj => absent ((h j).mpr ne s hj)⟩
  · intro priv yes
    refine ⟨must needs yes,?_⟩
    intro i
    refine ⟨?_,kept _ _ _⟩
    intro enabled
    obtain ⟨s,hs,only⟩ := priv i
    obtain ⟨j,hj,use⟩ := enabled s hs
    have e : j = i := Classical.byContradiction (fun n => only j n use)
    exact e ▸ hj

-- Counterexample if one silently assumes the cap is downward closed.
theorem mandatorySource :
    let needs : Req Unit Bool := fun _ b => b = true
    let yes : Unit → Prop := fun _ => True
    let no : Unit → Prop := fun _ => False
    let cap : (Bool → Prop) → Prop := fun a => a false
    (∃ a, cap a ∧ conforms needs yes no a) ∧ ¬cap (must needs yes) := by
  exact ⟨⟨fun _ => True,trivial,fun _ _ _ _ => trivial,fun _ h => False.elim h⟩,
    fun ⟨_,_,e⟩ => Bool.false_ne_true e⟩
end Realizable

namespace Effective
variable {X J K Y : Type}
def same (scope : X → Prop) (f g : X → Y) : Prop := ∀ x, scope x → f x = g x
def fits (scope : X → Prop) (old : J → X → Y) (target : X → Y) : Prop :=
  (∃ x, scope x) ∧ ∃ j, same scope (old j) target
def determined (scope : X → Prop) (key : X → K) (f : X → Y) : Prop :=
  ∀ x, scope x → ∀ y, scope y → key x = key y → f x = f y
def representatives (scope : X → Prop) (key : X → K) (tests : List X) : Prop :=
  (∀ x ∈ tests, scope x) ∧ ∀ x, scope x → ∃ z ∈ tests, key x = key z

-- A split in the target within a previously invisible class is a two-row
-- certificate against every old reading. Otherwise test one witness per class.
theorem keyExact (scope : X → Prop) (old : J → X → Y) (target : X → Y)
    (key : X → K) (tests : List X)
    (oldOK : ∀ j, determined scope key (old j)) (reps : representatives scope key tests) :
    fits scope old target ↔
      tests ≠ [] ∧ determined scope key target ∧
        ∃ j, ∀ x ∈ tests, old j x = target x := by
  constructor
  · rintro ⟨⟨x,hx⟩,j,h⟩
    obtain ⟨z,hz,_⟩ := reps.2 x hx
    refine ⟨List.ne_nil_of_mem hz,?_,j,fun f hf => h f (reps.1 f hf)⟩
    intro a ha b hb eq
    exact (h a ha).symm.trans ((oldOK j a ha b hb eq).trans (h b hb))
  · rintro ⟨ne,stable,j,h⟩
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    refine ⟨⟨x,reps.1 x hx⟩,j,?_⟩
    intro a ha
    obtain ⟨z,hz,eq⟩ := reps.2 a ha
    have ok := reps.1 z hz
    exact (oldOK j a ha z ok eq).trans ((h z hz).trans (stable a ha z ok eq).symm)

theorem collision (scope : X → Prop) (old : J → X → Y) (target : X → Y)
    (key : X → K) (oldOK : ∀ j, determined scope key (old j))
    (x y : X) (hx : scope x) (hy : scope y) (eq : key x = key y)
    (split : target x ≠ target y) : ¬fits scope old target := by
  rintro ⟨_,j,h⟩
  exact split ((h x hx).symm.trans ((oldOK j x hx y hy eq).trans (h y hy)))

theorem noEmpty (old : J → X → Y) (target : X → Y) :
    ¬fits (fun _ => False) old target := fun ⟨⟨_,h⟩,_⟩ => h

-- Keeping projections is enough for the observed outputs, but requires
-- a sound witness for each projected value and must include all live classes.
theorem rangeExact (scope : X → Prop) (key : X → K) (tests : List X) :
    (∀ x, scope x → ∃ z ∈ tests, key x = key z) ↔
    (∀ p : K → Prop, (∀ z ∈ tests, p (key z)) → ∀ x, scope x → p (key x)) := by
  constructor
  · rintro h p yes x hx
    obtain ⟨z,hz,e⟩ := h x hx
    exact e.symm ▸ yes z hz
  · exact fun h => h (fun v => ∃ z ∈ tests, v = key z) (fun z hz => ⟨z,hz,rfl⟩)
end Effective

#print axioms Realizable.minimal
#print axioms Realizable.kept
#print axioms Realizable.forcedIff
#print axioms Realizable.closed
#print axioms Realizable.feasible
#print axioms Realizable.fullPattern
#print axioms Realizable.freedom
#print axioms Realizable.mandatorySource
#print axioms Effective.keyExact
#print axioms Effective.collision
#print axioms Effective.noEmpty
#print axioms Effective.rangeExact

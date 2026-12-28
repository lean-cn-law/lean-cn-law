import Region

/- Test the *index*, holding fixed an independently established set of slots.
   Each query asks whether every member of one nonempty mask is good. -/
namespace Suite
open Frontier
variable {K : Type} (G : Mask K) (tests : Family K)
def Accepts (g m : Mask K) := (∃ x, m x) ∧ Sub m g
def Pass (A : Mask K) := ∀ m, tests m → (Accepts A m ↔ Accepts G m)
def Only (x : K) := ∃ m, tests m ∧ m x ∧ ∀ y, m y → y = x ∨ G y
def Positive (x : K) := ∃ m, tests m ∧ m x ∧ Sub m G

-- Exact agreement first forces the good slots seen in positive probes.
theorem coverage :
    (∀ A, Pass G tests A → Sub G A) ↔ ∀ x, G x → Positive G tests x := by
  constructor
  · intro test x good
    have ok : Pass G tests (Positive G tests) := by
      intro m t
      constructor
      · rintro ⟨l,s⟩
        refine ⟨l,fun y my => ?_⟩
        obtain ⟨p,_,py,h⟩ := s y my
        exact h y py
      · exact fun a => ⟨a.1,fun y my => ⟨m,t,my,a.2⟩⟩
    exact test _ ok x good
  · intro positives A ok x gx
    obtain ⟨m,t,my,s⟩ := positives x gx
    exact ((ok m t).mpr ⟨⟨x,my⟩,s⟩).2 x my

-- Query companions may be known good only because another test forces them.
def Exposed (x : K) :=
  ∃ m, tests m ∧ m x ∧ ∀ y, m y → y = x ∨ Positive G tests y

theorem safety :
    (∀ A, Pass G tests A → Sub A G) ↔ ∀ x, ¬ G x → Exposed G tests x := by
  constructor
  · intro test x bad
    apply Classical.byContradiction
    intro no
    apply bad
    apply test (fun y => y = x ∨ Positive G tests y) _ x (.inl rfl)
    intro m t
    constructor
    · rintro ⟨l,s⟩
      refine ⟨l,fun y my => ?_⟩
      rcases s y my with e|a
      · subst y
        exact (no ⟨m,t,my,s⟩).elim
      · obtain ⟨p,_,py,h⟩ := a
        exact h y py
    · exact fun a => ⟨a.1,fun y my => .inr ⟨m,t,my,a.2⟩⟩
  · intro isolate A ok x ax
    apply Classical.byContradiction
    intro bad
    obtain ⟨m,t,my,s⟩ := isolate x bad
    have pos : Accepts A m := by
      refine ⟨⟨x,my⟩,fun y z => ?_⟩
      rcases s y z with e|⟨p,u,py,h⟩
      · subst y
        exact ax
      · exact ((ok p u).mpr ⟨⟨y,py⟩,h⟩).2 y py
    exact bad (((ok m t).mp pos).2 x my)

theorem exact_suite :
    (∀ A, Pass G tests A → A = G) ↔
      (∀ x, G x → Positive G tests x) ∧ (∀ x, ¬ G x → Only G tests x) := by
  constructor
  · intro e
    have h := (coverage G tests).mp (fun A p => by rw [e A p]; exact fun _ a => a)
    refine ⟨h,fun x b => ?_⟩
    have t := (safety G tests).mp (fun A p => by rw [e A p]; exact fun _ a => a)
    obtain ⟨m,v,l,k⟩ := t x b
    refine ⟨m,v,l,fun y u => ?_⟩
    rcases k y u with a|⟨p,_,py,ok⟩
    · exact .inl a
    · exact .inr (ok y py)
  · rintro ⟨pos,neg⟩ A test
    apply anti _ ((coverage G tests).mpr pos A test)
    apply (safety G tests).mpr _ A test
    intro x bad
    obtain ⟨m,v,l,k⟩ := neg x bad
    exact ⟨m,v,l,fun y u => (k y u).imp_right (pos y)⟩

-- With only the mixed query {true,false} the good and bad slots can be
-- interchanged. The test rejects on both sides.
theorem cancellation :
    let a : Mask Bool := fun x => x = true
    let b : Mask Bool := fun x => x = false
    let f : Family Bool := fun m => m true ∧ m false
    Pass a f b ∧ ¬ Sub b a ∧ Only a f false := by
  intro a b f
  refine ⟨?_,fun sub => Bool.false_ne_true (sub false rfl),?_⟩
  · intro m t
    exact ⟨fun h => (Bool.false_ne_true (h.2 true t.1).symm).elim,
           fun h => (Bool.false_ne_true (h.2 false t.2)).elim⟩
  · refine ⟨fun _ => True,⟨trivial,trivial⟩,trivial,?_⟩
    intro y _
    cases y <;> simp [a]

theorem bridge (A m : Nat) :
    Region.takeOld true m A = true ↔ Accepts (Region.Holds A) (Region.Holds m) := by
  rw [Region.decode]
  exact ⟨fun x => x.2,fun x => ⟨rfl,x⟩⟩

-- One distinct test per negative slot, plus (if G has a member) a
-- different positive test. This lower bound does not count the cost of
-- constructing G or proving its independent relation to the source.
theorem lower (exactness : ∀ A, Pass G tests A → A = G) :
    ∃ assign : {x // ¬ G x} → Mask K,
      (∀ x, tests (assign x) ∧ ¬ Accepts G (assign x)) ∧
      (∀ x y, assign x = assign y → x = y) ∧
      ((∃ x, G x) → ∃ p, tests p ∧ Accepts G p ∧ ∀ x, assign x ≠ p) := by
  obtain ⟨pos,neg⟩ := (exact_suite G tests).mp exactness
  let src := fun x : {x // ¬ G x} => neg x.val x.property
  let f := fun x => Classical.choose (src x)
  have h (x : {x // ¬ G x}) : tests (f x) ∧ f x x.val ∧ ∀ y, f x y → y = x.val ∨ G y :=
    Classical.choose_spec (src x)
  have n (x : {x // ¬ G x}) : ¬ Accepts G (f x) :=
    fun a => x.property (a.2 _ (h x).2.1)
  refine ⟨f,fun x => ⟨(h x).1,n x⟩,?_,?_⟩
  · intro x y e
    have m : f y x.val := e ▸ (h x).2.1
    exact Subtype.ext (((h y).2.2 _ m).resolve_right x.property)
  · rintro ⟨x,g⟩
    obtain ⟨p,t,m,r⟩ := pos x g
    exact ⟨p,t,⟨⟨x,m⟩,r⟩,fun a e => n a (e.symm ▸ (show Accepts G p from ⟨⟨x,m⟩,r⟩))⟩

def optimum : Family K := fun p =>
  ((∃ x, G x) ∧ p = G) ∨ ∃ x, ¬ G x ∧ p = fun y => y = x

theorem upper : ∀ A, Pass G (optimum G) A → A = G := by
  apply (exact_suite _ _).mpr
  constructor
  · exact fun x g => ⟨G, .inl ⟨⟨x,g⟩,rfl⟩,g,fun _ a => a⟩
  · exact fun x b =>
      ⟨fun y => y = x,.inr ⟨x,b,rfl⟩,rfl,fun _ h => .inl h⟩

end Suite

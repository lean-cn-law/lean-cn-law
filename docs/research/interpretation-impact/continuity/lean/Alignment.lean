import Bulletin
namespace Alignment
variable {X Y : Type}
def sameEnds (p q : X → Y → Prop) :=
  (∀ a, (∃ b, p a b) ↔ ∃ b, q a b) ∧ (∀ b, (∃ a, p a b) ↔ ∃ a, q a b)
def inside (p q : X → Y → Prop) := ∀ a b, p a b → q a b
def forced (p : X → Y → Prop) (a : X) (b : Y) :=
  (∀ t, p a t → t = b) ∨ (∀ s, p s b → s = a)
def enough (p allowed : X → Y → Prop) :=
  ∀ q, inside q allowed → sameEnds p q → ∀ a b, p a b ↔ q a b
def noExtra (p allowed : X → Y → Prop) :=
  ∀ a b, allowed a b → (∃ y, p a y) → (∃ x, p x b) → p a b

-- All subrelations of allowed with the same two projections are in scope.
-- No functionality, multiplicity or total-order restrictions are smuggled in.
theorem exact (p allowed : X → Y → Prop) (h : inside p allowed) :
    enough p allowed ↔ noExtra p allowed ∧ ∀ a b, p a b → forced p a b := by
  constructor
  · intro test
    constructor
    · intro a b ok row col
      let q := fun x y => p x y ∨ x = a ∧ y = b
      have sub : inside q allowed := by
        rintro x y (e|⟨rfl,rfl⟩)
        · exact h x y e
        · exact ok
      have ends : sameEnds p q := by
        constructor
        · intro x
          constructor
          · rintro ⟨y,e⟩; exact ⟨y,.inl e⟩
          · rintro ⟨y,e|⟨rfl,_⟩⟩
            · exact ⟨y,e⟩
            · exact row
        · intro y
          constructor
          · rintro ⟨x,e⟩; exact ⟨x,.inl e⟩
          · rintro ⟨x,e|⟨_,rfl⟩⟩
            · exact ⟨x,e⟩
            · exact col
      exact (test q sub ends a b).2 (.inr ⟨rfl,rfl⟩)
    · intro a b edge
      apply Classical.byContradiction
      intro bad
      let q := fun x y => p x y ∧ ¬(x = a ∧ y = b)
      have ends : sameEnds p q := by
        constructor
        · intro x
          constructor
          · rintro ⟨y,e⟩
            apply Classical.byContradiction
            intro miss
            obtain ⟨rfl,_⟩ := Classical.byContradiction
              (fun z : ¬(x = a ∧ y = b) => miss ⟨y,e,z⟩)
            exact bad (.inl (fun t w => Classical.byContradiction
              fun ne => miss ⟨t,w,fun m => ne m.2⟩))
          · rintro ⟨y,e,_⟩; exact ⟨y,e⟩
        · intro y
          constructor
          · rintro ⟨x,e⟩
            apply Classical.byContradiction
            intro miss
            obtain ⟨_,rfl⟩ := Classical.byContradiction
              (fun z : ¬(x = a ∧ y = b) => miss ⟨x,e,z⟩)
            exact bad (.inr (fun t w => Classical.byContradiction
              fun ne => miss ⟨t,w,fun m => ne m.1⟩))
          · rintro ⟨x,e,_⟩; exact ⟨x,e⟩
      exact ((test q (fun x y e => h x y e.1) ends a b).1 edge).2 ⟨rfl,rfl⟩
  · rintro ⟨closed,force⟩ q sub ends
    have le : inside q p := fun x y e => closed x y (sub x y e)
      ((ends.1 x).2 ⟨y,e⟩) ((ends.2 y).2 ⟨x,e⟩)
    intro a b
    refine ⟨?_,le a b⟩
    intro e
    rcases force a b e with row | col
    · obtain ⟨y,u⟩ := (ends.1 a).1 ⟨b,e⟩
      rwa [← row y (le a y u)]
    · obtain ⟨x,u⟩ := (ends.2 b).1 ⟨a,e⟩
      rwa [← col x (le x b u)]

theorem deterministic (p allowed : X → Y → Prop) (h : inside p allowed)
    (fn : ∀ a b c, allowed a b → allowed a c → b = c) : enough p allowed := by
  apply (exact p allowed h).2
  constructor
  · rintro a b u ⟨y,v⟩ _
    rwa [fn a b y u (h a y v)]
  · exact fun a b u => .inl (fun t v => fn a t b (h a t v) (h a b u))

theorem crossing : sameEnds (fun a b : Bool => a = b) (fun a b => a ≠ b) ∧
    ¬ enough (fun a b : Bool => a = b) (fun _ _ => True) := by
  have swap : sameEnds (fun a b : Bool => a = b) (fun a b => a ≠ b) := by
    constructor <;> intro i <;> cases i <;> decide
  exact ⟨swap,fun h => (h (fun a b => a ≠ b) (fun _ _ _ => trivial) swap true true).1 rfl rfl⟩
end Alignment

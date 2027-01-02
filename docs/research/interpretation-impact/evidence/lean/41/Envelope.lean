import Three
namespace Env41
open R41A
variable {X I : Type}
structure Book (X I : Type) where
  base : X → Prop
  rules : (X → Prop) → X → Prop
  allow : X → Prop
  yes : I → X → Prop
variable (b : Book X I)

def closed (t : X → Prop) := ∀ p x, b.rules p x → (∀ y, p y → t y) → t x
def fits (t : X → Prop) :=
  (∀ x, b.base x → t x) ∧ closed b t ∧ (∀ x, t x → b.allow x) ∧
  ∀ i, ∃ x, b.yes i x ∧ t x
def seed (f : I → X) (extra : X → Prop) (x : X) :=
  b.base x ∨ (∃ i, f i = x) ∨ extra x
def hull (f : I → X) (extra : X → Prop) := Reach (seed b f extra) b.rules
def viable (f : I → X) (extra : X → Prop) :=
  (∀ i, b.yes i (f i)) ∧ ∀ x, hull b f extra x → b.allow x
def feasible := ∃ t, fits b t
def may (x : X) := ∃ t, fits b t ∧ t x
def must (x : X) := ∀ t, fits b t → t x
def noneYet : X → Prop := fun _ => False

theorem construct {f : I → X} {extra : X → Prop} (v : viable b f extra) :
    fits b (hull b f extra) ∧ ∀ x, extra x → hull b f extra x :=
  ⟨⟨fun _ h => .base (.inl h), fun _ _ e h => .step e h, v.2,
    fun i => ⟨f i, v.1 i,.base (.inr (.inl ⟨i,rfl⟩))⟩⟩,fun _ e => .base (.inr (.inr e))⟩

theorem shrink {t : X → Prop} (m : fits b t) (extra : X → Prop)
    (h : ∀ x, extra x → t x) :
    ∃ f, viable b f extra ∧ ∀ x, hull b f extra x → t x := by
  let f := fun i => Classical.choose (m.2.2.2 i)
  have pick : ∀ i, b.yes i (f i) ∧ t (f i) := fun i => Classical.choose_spec (m.2.2.2 i)
  have inc : ∀ x, hull b f extra x → t x := by
    refine (coverage_iff _ _ _).mpr ⟨t,?_,m.2.1,fun _ a => a⟩
    rintro x (a|⟨i,rfl⟩|u)
    · exact m.1 _ a
    · exact (pick i).2
    · exact h x u
  exact ⟨f,⟨fun i => (pick i).1,fun x a => m.2.2.1 x (inc x a)⟩,inc⟩

theorem consistency : feasible b ↔ ∃ f, viable b f noneYet := by
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨f,v,_⟩ := shrink b m noneYet fun _ h => h.elim
    exact ⟨f,v⟩
  · rintro ⟨f,v⟩
    exact ⟨_,(construct b v).1⟩

theorem possible (x : X) : may b x ↔ ∃ f, viable b f (· = x) := by
  constructor
  · rintro ⟨t,m,h⟩
    obtain ⟨f,v,_⟩ := shrink b m (· = x) (by rintro _ rfl; exact h)
    exact ⟨f,v⟩
  · rintro ⟨f,v⟩
    exact ⟨_,(construct b v).1,(construct b v).2 x rfl⟩

theorem forced (x : X) : must b x ↔ ∀ f, viable b f noneYet → hull b f noneYet x := by
  constructor
  · exact fun h _ v => h _ (construct b v).1
  · intro h t m
    obtain ⟨f,v,inc⟩ := shrink b m noneYet fun _ e => e.elim
    exact inc x (h f v)

def uniform (r : X → Prop) := ∀ t, fits b t → ∀ x, t x → r x
def existsGood (r : X → Prop) := ∃ t, fits b t ∧ ∀ x, t x → r x

theorem uniformIff (r : X → Prop) :
    uniform b r ↔ ∀ x, ¬r x → ∀ f, ¬ viable b f (· = x) := by
  constructor
  · intro h x n f v
    exact n (h _ (construct b v).1 _ ((construct b v).2 _ rfl))
  · intro h t m x v
    apply Classical.byContradiction
    intro n
    obtain ⟨f,u⟩ := (possible b x).mp ⟨t,m,v⟩
    exact h x n f u

theorem someIff (r : X → Prop) :
    existsGood b r ↔ ∃ f, viable b f noneYet ∧ ∀ x, hull b f noneYet x → r x := by
  constructor
  · rintro ⟨t,m,h⟩
    obtain ⟨f,v,c⟩ := shrink b m noneYet fun _ e => e.elim
    exact ⟨f,v,fun x p => h x (c x p)⟩
  · rintro ⟨f,v,h⟩
    exact ⟨_,(construct b v).1,h⟩

/-- A positive group does not certify either of its members. -/
def eitherBook : Book Bool Unit :=
  ⟨fun _ => False,fun _ _ => False,fun _ => True,fun _ _ => True⟩
theorem notPointwise :
    feasible eitherBook ∧ (∀ x, ¬ must eitherBook x) ∧ ¬ existsGood eitherBook (fun _ => False) := by
  have one (x : Bool) : fits eitherBook (· = x) :=
    ⟨fun _ h => h.elim,fun _ _ h => h.elim,fun _ _ => trivial,fun _ => ⟨x,trivial,rfl⟩⟩
  refine ⟨⟨_,one true⟩,?_,?_⟩
  · intro x h
    have e := h _ (one (!x))
    cases x <;> contradiction
  · rintro ⟨t,m,h⟩
    obtain ⟨x,_,e⟩ := m.2.2.2 ()
    exact h x e

/-- Two mutually exclusive positive witnesses cannot be pooled. -/
theorem noUnion :
    let rule := fun (t : Fin 3 → Prop) => (t 0 → t 1 → t 2) ∧ ¬ t 2
    rule (· = 0) ∧ rule (· = 1) ∧ ¬rule (fun x => x = 0 ∨ x = 1) := by
  simp
end Env41

#print axioms Env41.construct
#print axioms Env41.shrink
#print axioms Env41.consistency
#print axioms Env41.possible
#print axioms Env41.forced
#print axioms Env41.uniformIff
#print axioms Env41.someIff
#print axioms Env41.notPointwise
#print axioms Env41.noUnion

import Certificate
import TransferLib
namespace Reuse40
open Cert40
variable {W X A Q F Y : Type}

/-- An emitted label denotes a whole version-specific reading (or full answer vector)
    when cross-fact identity is part of the task. -/
structure Batch (W X A Q : Type) [DecidableEq A] where
  p : Panel X Q
  law : W → Prop
  code : W → X
  target : W → A → Prop
  run : X → List A
  evidence : Evidence p law code
  forward : ∀ w a, law w → target w a → a ∈ run (code w)
  backward : ∀ w a, law w → code w ∈ p.seed → a ∈ run (code w) → target w a
  gap : pending (emit run p.seed) (emit run (hi p)) = []

variable [DecidableEq A]
def legal (b : Batch W X A Q) (a : A) := ∃ w, b.law w ∧ b.target w a
def labels (b : Batch W X A Q) := emit b.run b.p.seed

theorem certificate (b : Batch W X A Q) (a : A) : legal b a ↔ a ∈ labels b :=
  master b.p b.law b.code b.target b.run b.evidence b.forward b.backward b.gap a

def transfer (l r : Batch W X A Q) (f g : A → F → Y) (D : F → Prop) :=
  ∀ a, legal l a → ∃ b, legal r b ∧ ∀ x, D x → f a x = g b x

theorem bridge (l r : Batch W X A Q) (f g : A → F → Y) (D : F → Prop) :
    transfer l r f g D ↔ Trace24.incl D ((labels l).map f) ((labels r).map g) := by
  constructor
  · intro h u m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,mb,agree⟩ := h a ((certificate ..).mpr ma)
    exact ⟨g b,List.mem_map.mpr ⟨b,(certificate ..).mp mb,rfl⟩,agree⟩
  · intro h a m
    obtain ⟨v,mv,agree⟩ := h (f a) (List.mem_map.mpr ⟨a,(certificate ..).mp m,rfl⟩)
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mv
    exact ⟨b,(certificate ..).mpr mb,agree⟩

theorem recheck (l r : Batch W X A Q) (f g : A → F → Y) (D R : F → Prop) :
    (transfer l r f g (fun x => D x ∧ ¬R x) ∧ transfer r l g f (fun x => D x ∧ ¬R x)) ↔
      Review24.hits (Review24.conflict D ((labels l).map f) ((labels r).map g)) R := by
  rw [bridge,bridge]
  exact Review24.hitIff _ _ _ _

theorem perFact (l r : Batch W X A Q) (f g : A → F → Y) (x : F) :
    (∀ y, (∃ i, legal l i ∧ f i x = y) ↔ (∃ i, legal r i ∧ g i x = y)) ↔
      Change.covered (fun _ => legal l) (fun _ => legal r)
        (fun z i => f i z) (fun z i => g i z) x ∧
      Change.covered (fun _ => legal r) (fun _ => legal l)
        (fun z i => g i z) (fun z i => f i z) x :=
  Change.exact (fun _ => legal l) (fun _ => legal r) (fun z i => f i z) (fun z i => g i z) x

/-- A common reading must match both coordinates, not one choice per coordinate. -/
def old : List (Bool → Bool) := [fun _ => false,fun _ => true]
def later : List (Bool → Bool) := [id,(!·)]
theorem trap :
    (∀ x y : Bool, (∃ u ∈ old, u x = y) ∧ (∃ v ∈ later, v x = y)) ∧
    ¬ Trace24.same (fun _ => True) old later := by
  constructor
  · intro x y
    constructor
    · cases y
      · exact ⟨_,List.mem_cons_self,rfl⟩
      · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩
    · by_cases eq : x = y
      · exact ⟨id,List.mem_cons_self,eq⟩
      · exact ⟨(!·),List.mem_cons_of_mem _ List.mem_cons_self,by cases x <;> cases y <;> simp_all⟩
  · intro h
    obtain ⟨v,m,ok⟩ := h.1 (fun _ => false) List.mem_cons_self
    rcases List.mem_cons.mp m with e|e
    · subst v
      exact Bool.false_ne_true (ok true trivial)
    · have eq := List.mem_singleton.mp e
      subst v
      exact Bool.false_ne_true (ok false trivial)
end Reuse40

#print axioms Reuse40.certificate
#print axioms Reuse40.bridge
#print axioms Reuse40.recheck
#print axioms Reuse40.perFact
#print axioms Reuse40.trap

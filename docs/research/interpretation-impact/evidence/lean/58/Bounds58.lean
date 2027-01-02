import Audit58
namespace Bounds58
open Source58 Tree58 Forest58 Question58 Class57
variable {W A K N F : Type}
abbrev Space (F : Type) := (F → Prop) → Prop
def Sub (s t : Space F) := ∀ r, s r → t r
def Between (lo hi s : Space F) := Sub lo s ∧ Sub s hi

theorem down {lo hi : Space F} (sub : Sub lo hi) {field : W → F → Cell A} {key : W → K}
    (h : Safe hi field key) : Safe lo field key :=
  fun r hr => h r (sub r hr)

-- External licenses may impose non-grammatical constraints. Both endpoints
-- really are admissible here. They need no common principle beyond inclusion.
theorem tight {lo hi : Space F} (sub : Sub lo hi) (field : W → F → Cell A) (key : W → K) :
    ((∀ s, Between lo hi s → Safe s field key) ↔ Safe hi field key) ∧
    ((∀ s, Between lo hi s → ¬ Safe s field key) ↔ ¬ Safe lo field key) := by
  constructor
  · exact ⟨fun h => h hi ⟨sub,fun _ e => e⟩,fun h _ m => down m.2 h⟩
  · exact ⟨fun h => h lo ⟨fun _ e => e,sub⟩,fun h _ m a => h (down m.1 a)⟩

def threat (field : W → F → Cell A) (key : W → K) (r : F → Prop) :=
  ∃ a, r a ∧ ¬ Stable key (fun w => field w a)

theorem noThreat (s : Space F) (field : W → F → Cell A) (key : W → K) :
    Safe s field key ↔ ∀ r, s r → ¬ threat field key r := by
  rw [← sufficientIff]
  constructor
  · rintro h r hr ⟨a,m,fail⟩
    exact fail (h a ⟨r,hr,m⟩)
  · rintro h a ⟨r,hr,m⟩
    exact Classical.byContradiction fun no => h r hr ⟨a,m,no⟩

-- The queries allowed here ask "is this whole profile licensed?".
-- Point queries on arbitrary terms or bundled questions have different bounds.
def Decides (lo hi : Space F) (field : W → F → Cell A) (key : W → K) (ask : Space F) :=
  ∀ s t, Between lo hi s → Between lo hi t → (∀ r, ask r → (s r ↔ t r)) →
    (Safe s field key ↔ Safe t field key)

theorem profileQueries {lo hi : Space F} (sub : Sub lo hi) {field : W → F → Cell A}
    {key : W → K} (safe : Safe lo field key) (ask : Space F) :
    Decides lo hi field key ask ↔ ∀ r, hi r → threat field key r → ask r := by
  constructor
  · intro h r hr bad
    apply Classical.byContradiction
    intro miss
    let extra : Space F := fun t => lo t ∨ t = r
    have e : Between lo hi extra :=
      ⟨fun _ m => .inl m,fun t m => m.elim (sub t) (fun eq => eq.symm ▸ hr)⟩
    have same : ∀ t, ask t → (lo t ↔ extra t) := by
      intro t q
      exact ⟨fun m => .inl m,fun m => m.resolve_right fun eq => miss (eq ▸ q)⟩
    have more := (h lo extra ⟨fun _ m => m,sub⟩ e same).mp safe
    exact (noThreat extra field key).mp more r (.inr rfl) bad
  · intro all s t sm tm eq
    rw [noThreat,noThreat]
    constructor
    · exact fun h r rt bad => h r ((eq r (all r (tm.2 r rt) bad)).mpr rt) bad
    · exact fun h r rs bad => h r ((eq r (all r (sm.2 r rs) bad)).mp rs) bad

-- A finite upper grammar may have arbitrarily many trees and still a finite
-- universe of possible marks. Only equality per admitted profile is queried.
theorem upper [DecidableEq N] (g : Grammar N F) (s : N) (field : W → F → Cell A)
    (key : W → K) :
    Safe (Profile g s) field key ↔ ∀ a ∈ may g s, Stable key (fun x => field x a) := by
  rw [← sufficientIff]
  simp only [mayIff,Possible]

-- If a common upper bound is omitted, no tested field need witness the omission.
theorem sameEvidence :
    ∃ (lo hi : Space Bool) (field : Bool → Bool → Cell Unit),
      (∃ r, lo r) ∧ Sub lo hi ∧ Safe lo field (fun _ => ()) ∧
      ¬ Safe hi field (fun _ => ()) ∧ (∀ r, lo r → (lo r ↔ hi r)) := by
  let lo : Space Bool := fun r => r = (fun b => b = false)
  let hi : Space Bool := fun r => lo r ∨ r = (fun b => b = true)
  let field := fun x a => Cell.known (A:=Unit) (if a = true then x else false)
  refine ⟨lo,hi,field,⟨_,rfl⟩,fun _ h => .inl h,?_,?_,fun _ m => ⟨fun _ => .inl m,fun _ => m⟩⟩
  · apply (sufficientIff lo field _).mp
    rintro a ⟨r,h,m⟩ x y _
    change r = (fun b => b = false) at h
    subst r
    have eq : a = false := m
    simp [eq,field]
  · intro h
    have q := (sufficientIff hi field _).mpr h true
      ⟨fun b => b = true,.inr rfl,rfl⟩ false true rfl
    simp [field] at q
end Bounds58
#print axioms Bounds58.down
#print axioms Bounds58.tight
#print axioms Bounds58.noThreat
#print axioms Bounds58.profileQueries
#print axioms Bounds58.upper
#print axioms Bounds58.sameEvidence

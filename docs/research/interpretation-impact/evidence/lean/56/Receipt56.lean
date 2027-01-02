import Frontier56
import Continuation54
import Witness54
import Sharp54
import Dual54

namespace Receipt56
open Open56
variable {W P O F : Type} (L : W → P → Prop) (obs : W → O)
def supported (o : O) := ∃ w, obs w = o
def issued (o : O) (a : P → Prop) :=
  supported obs o ∧ ∀ w, obs w = o → L w = a

-- Empty reports are rejected; a legitimate empty answer set is still a possible output.
theorem exact (o : O) :
    (∃ a, issued L obs o a) ↔ supported obs o ∧ ∀ p, ¬gap obs L o p := by
  constructor
  · rintro ⟨a,u,g⟩
    refine ⟨u,?_⟩
    rintro p ⟨⟨x,hx,t⟩,n⟩
    apply n
    intro w hw
    rw [g w hw,← g x hx]
    exact t
  · rintro ⟨u,b⟩
    refine ⟨may obs L o,u,?_⟩
    intro w hw
    exact funext fun p => propext ⟨fun h => ⟨w,hw,h⟩,fun h =>
      (Classical.byContradiction fun n => b p ⟨h,fun m => n (m w hw)⟩)⟩

theorem unique (o : O) (a b : P → Prop) (ha : issued L obs o a) (hb : issued L obs o b) :
    a = b := by
  obtain ⟨w,h⟩ := ha.1
  exact (ha.2 w h).symm.trans (hb.2 w h)

theorem impossible (o : O) (a : P → Prop) (no : ¬ supported obs o) :
    (∀ p, ¬gap obs L o p) ∧ ¬issued L obs o a := by
  exact ⟨fun _ h => no (let ⟨x,g,_⟩ := h.1; ⟨x,g⟩), fun h => no h.1⟩

-- The zero-bit catalogue and an actual report must pass different tests.
theorem admission (ok : P → Prop) (uses : P → F → Prop) (n : Nat) :
    Frontier56.identify ok uses L obs n 0 ↔
      Frontier56.bound ok uses L n ∧ ∀ o, supported obs o → ∃ a, issued L obs o a := by
  rw [Frontier56.zero]
  apply and_congr_right
  intro _
  constructor
  · rintro h _ ⟨w,rfl⟩
    exact ⟨L w,⟨w,rfl⟩,fun x e => h x w e⟩
  · intro h x y e
    obtain ⟨a,_,t⟩ := h _ ⟨y,rfl⟩
    exact (t _ e).trans (t y rfl).symm

-- With a zero-feature parse, one mandatory slot cannot express an empty target.
theorem off :
    let op := fun _ : Unit => True
    let need := fun (_ _ : Unit) => False
    let wanted := fun w : Bool => fun _ : Unit => w = true
    Frontier56.identify op need wanted id 1 0 ∧
      ∀ n, ¬Gate56.fitsAll op need (fun _ => True) wanted n := by
  intro op need wanted
  have gen (w : Bool) : ∃ v : Frontier56.Pack Unit 1,
      Frontier56.result op need v = wanted w := by
    cases w
    · refine ⟨⟨0,fun _ _ => False⟩,funext fun p => propext ⟨?_,?_⟩⟩
      · rintro ⟨i,_⟩
        exact Fin.elim0 i
      · intro h
        cases h
    · refine ⟨⟨1,fun _ _ => False⟩,funext fun p => propext ⟨fun _ => rfl,?_⟩⟩
      exact fun _ => ⟨(0 : Fin 1),trivial,fun _ h => h⟩
  refine ⟨(Frontier56.zero _ _ _ _ _).mpr
    ⟨(Frontier56.pack _ _ _ _).mpr gen,fun x y e => congrArg wanted e⟩,?_⟩
  intro n h
  obtain ⟨d,a⟩ := (Colour54.exact _ _ _ _).mpr (h true trivial)
  have ex : Basis50.family op need d () := by rw [a]
  obtain ⟨i,_⟩ := ex
  obtain ⟨d',v⟩ := (Colour54.exact _ _ _ _).mpr (h false trivial)
  have bad : Basis50.family op need d' () := ⟨i,trivial,fun _ h => False.elim h⟩
  rw [v] at bad
  cases bad
end Receipt56
#print axioms Receipt56.exact
#print axioms Receipt56.unique
#print axioms Receipt56.impossible
#print axioms Receipt56.admission
#print axioms Receipt56.off

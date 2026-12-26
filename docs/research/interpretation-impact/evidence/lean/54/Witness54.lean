import Colour54
namespace Witness54
open Basis50
variable {W P F H O I : Type} (ok : P → Prop) (uses : P → F → Prop)
  (L : W → P → Prop) (rel : P → H → Prop) (obs : W → O)

-- H may itself be a complete joint outcome with reasons, rather than a single head.
def answers (B : P → Prop) (h : H) := ∃ p, B p ∧ rel p h
def demand (o : O) := {h : H // ∃ w, obs w = o ∧ answers rel (L w) h}
def admissible (o : O) (p : P) := ∀ w, obs w = o → L w p
def solves (o : O) (d : I → F → Prop) :=
  (∀ p, family ok uses d p → admissible L obs o p) ∧
  ∀ w, obs w = o → answers rel (family ok uses d) = answers rel (L w)

def supports (o : O) (I : Type) :=
  ∃ (pick : demand L rel obs o → P) (paint : demand L rel obs o → I),
  (∀ a, ok (pick a) ∧ rel (pick a) a.val) ∧
    ∀ i p, ok p → ¬admissible L obs o p →
      ∃ f, uses p f ∧ ∀ a, paint a = i → ¬uses (pick a) f

-- Choose a witness for each demanded outcome, then colour the witnesses jointly.
theorem joint (o : O) (I : Type) :
    (∃ d : I → F → Prop, solves ok uses L rel obs o d) ↔ supports ok uses L rel obs o I := by
  constructor
  · rintro ⟨d,s,t⟩
    have e (a : demand L rel obs o) :
        ∃ v : P × I, generate ok uses (d v.2) v.1 ∧ rel v.1 a.val := by
      obtain ⟨w,h,r⟩ := a.property
      rw [← t w h] at r
      obtain ⟨p,⟨i,g⟩,q⟩ := r
      exact ⟨(p,i),g,q⟩
    let v := fun a => Classical.choose (e a)
    have g (a) : generate ok uses (d (v a).2) (v a).1 ∧ rel (v a).1 a.val :=
      Classical.choose_spec (e a)
    refine ⟨fun a => (v a).1,fun a => (v a).2,fun a => ⟨(g a).1.1,(g a).2⟩,?_⟩
    intro i p op n
    apply Classical.byContradiction
    intro bad
    apply n
    apply s p
    refine ⟨i,op,?_⟩
    intro f m
    apply Classical.byContradiction
    intro nf
    apply bad
    refine ⟨f,m,?_⟩
    intro a eq h
    apply nf
    rw [← eq]
    exact (g a).1.2 f h
  · rintro ⟨pick,paint,g,b⟩
    let d (i : I) (f : F) := ∃ a, paint a = i ∧ uses (pick a) f
    have sound (p) : family ok uses d p → admissible L obs o p := by
      rintro ⟨i,m,u⟩
      apply Classical.byContradiction
      intro n
      obtain ⟨f,r,c⟩ := b i p m n
      obtain ⟨a,t,h⟩ := u f r
      exact c a t h
    refine ⟨d,sound,?_⟩
    intro w hw
    apply funext
    intro h
    apply propext
    constructor
    · rintro ⟨p,m,u⟩
      exact ⟨p,sound p m w hw,u⟩
    · intro z
      let a : demand L rel obs o := ⟨h,w,hw,z⟩
      exact ⟨pick a,⟨paint a,(g a).1,fun _ m => ⟨a,rfl,m⟩⟩,(g a).2⟩

theorem cost (o : O) (n : Nat) :
    ((∃ d : Fin n → F → Prop, solves ok uses L rel obs o d) ∧
      ∀ m, (∃ d : Fin m → F → Prop, solves ok uses L rel obs o d) → n ≤ m) ↔
    supports ok uses L rel obs o (Fin n) ∧
      ∀ m, m < n → ¬supports ok uses L rel obs o (Fin m) := by
  simp only [joint]
  constructor
  · exact fun ⟨g,b⟩ => ⟨g,fun m h a => Nat.not_lt_of_ge (b m a) h⟩
  · exact fun ⟨g,b⟩ => ⟨g,fun m a => Nat.le_of_not_gt (fun h => b m h a)⟩

-- All worlds have the very same answer, yet no shared reading can justify it.
theorem disjoint (I : Type) :
    let a := fun w p : Bool => p = w
    let r := fun (_ : Bool) (_ : Unit) => True
    (∀ x y, answers r (a x) = answers r (a y)) ∧
    ¬∃ d : I → Bool → Prop, solves (fun _ => True) Eq a r (fun _ => ()) () d := by
  dsimp only
  constructor
  · exact fun x y => funext fun _ => propext ⟨fun _ => ⟨y,rfl,trivial⟩,fun _ => ⟨x,rfl,trivial⟩⟩
  · rintro ⟨d,s,t⟩
    have h := congrFun (t true rfl) ()
    have yes : answers (fun (_ : Bool) (_ : Unit) => True) (fun p => p = true) () :=
      ⟨true,rfl,trivial⟩
    obtain ⟨p,hp,_⟩ := h.symm ▸ yes
    have e : false = true := (s p hp false rfl).symm.trans (s p hp true rfl)
    cases e
end Witness54
#print axioms Witness54.joint
#print axioms Witness54.cost
#print axioms Witness54.disjoint

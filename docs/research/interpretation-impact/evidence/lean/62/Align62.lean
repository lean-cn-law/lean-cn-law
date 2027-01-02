import Durable62
/-!
We do not assume the internal derivations are the external source of truth.
Exactly which *positive observations* can tell two answer relations apart?
For a fixed scope p, a discrepancy has a principal observation witness.
The replacement witness must be from the very same admissible pool X.
-/
namespace Align62
open Core62 Durable62 Isolation62 Weak62 Release62 PeerC62
variable {W G K : Type} {A : (W → Prop) → Prop} {e : K → W → Prop}
    {q t : G → W → Prop} {o : G → Prop} {p : W → Prop}

def Out (X p : W → Prop) (q : G → W → Prop) (g : G) :=
  Hit X (fun w => p w ∧ q g w)
def Covers (A : (W → Prop) → Prop) (e : K → W → Prop) (p : W → Prop)
    (q t : G → W → Prop) :=
  ∀ X, A X → ∀ g w, X w → p w → q g w →
    ∃ v, X v ∧ p v ∧ Follows e w v ∧ t g v
def Same (A : (W → Prop) → Prop) (e : K → W → Prop) (p : W → Prop)
    (q t : G → W → Prop) := Covers A e p q t ∧ Covers A e p t q
def Preserves (A : (W → Prop) → Prop) (e : K → W → Prop) (p : W → Prop)
    (q t : G → W → Prop) :=
  ∀ r, Up e r → ∀ X, A X → ∀ g, Out X (fun w => p w ∧ r w) q g →
    Out X (fun w => p w ∧ r w) t g
def Obstruction (A : (W → Prop) → Prop) (e : K → W → Prop) (p : W → Prop)
    (q t : G → W → Prop) :=
  ∃ X, A X ∧ ∃ g w, X w ∧ p w ∧ q g w ∧
    ¬Out X (fun v => p v ∧ Follows e w v) t g

theorem iff_cover : Preserves A e p q t ↔ Covers A e p q t := by
  constructor
  · intro h X x g w z a b
    obtain ⟨v,u,⟨c,d⟩,s⟩ := h _ (principal_up w) X x g ⟨w,z,⟨a,fun _ k => k⟩,b⟩
    exact ⟨v,u,c,d,s⟩
  · rintro h r upR X x g ⟨w,z,⟨a,b⟩,c⟩
    obtain ⟨v,u,i,j,k⟩ := h X x g w z a c
    exact ⟨v,u,⟨i,upR w v j b⟩,k⟩

theorem precise : Same A e p q t ↔ ∀ r, Up e r → ∀ X, A X → ∀ g,
    (Out X (fun w => p w ∧ r w) q g ↔ Out X (fun w => p w ∧ r w) t g) :=
  ⟨fun h r u X a g => ⟨iff_cover.mpr h.1 r u X a g,iff_cover.mpr h.2 r u X a g⟩,
   fun h => ⟨iff_cover.mp (fun r u X a g => (h r u X a g).mp),
     iff_cover.mp (fun r u X a g => (h r u X a g).mpr)⟩⟩

theorem obstruction : ¬ Preserves A e p q t ↔ Obstruction A e p q t := by
  rw [iff_cover]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro X x g w z a b
    apply Classical.byContradiction
    intro missing
    apply no
    refine ⟨X,x,g,w,z,a,b,?_⟩
    rintro ⟨v,u,⟨c,d⟩,s⟩
    exact missing ⟨v,u,c,d,s⟩
  · rintro ⟨X,x,g,w,z,a,b,no⟩ h
    obtain ⟨v,u,c,d,s⟩ := h X x g w z a b
    exact no ⟨v,u,⟨c,d⟩,s⟩

theorem enough (s : Same A e p q t) {r : W → Prop} (inc : Up e r) (sub : Sub r p)
    {X} (x : A X) : Exact X r q o ↔ Exact X r t o := by
  have b : (fun w => p w ∧ r w) = r :=
    funext fun w => propext ⟨And.right,fun a => ⟨sub _ a,a⟩⟩
  have a := precise.mp s r inc X x
  rw [b] at a
  exact ⟨fun h g => (h g).trans (a g), fun h g => (h g).trans (a g).symm⟩

theorem pointwise (h : ∀ X, A X → ∀ w, X w → p w → ∀ g, q g w ↔ t g w) :
    Same A e p q t :=
  ⟨fun X a g w x y b => ⟨w,x,y,fun _ u => u,(h X a w x y g).mp b⟩,
   fun X a g w x y b => ⟨w,x,y,fun _ u => u,(h X a w x y g).mpr b⟩⟩

theorem lossy :
    let a := fun X : Bool → Prop => ∀ w, X w
    let flat := fun (_ : Unit) (_ : Bool) => True
    let split := fun k w : Bool => k = w
    let p := fun (_ : Bool) => True
    let q := fun (_ : Unit) w => w = true
    let t := fun (_ : Unit) w => w = false
    Same a flat p q t ∧ ¬Same a split p q t ∧ ¬(q () true ↔ t () true) := by
  refine ⟨⟨?_,?_⟩,?_,by simp⟩
  · exact fun _ h _ _ _ _ _ => ⟨false,h _,trivial,fun _ z => z,rfl⟩
  · exact fun _ h _ _ _ _ _ => ⟨true,h _,trivial,fun _ z => z,rfl⟩
  · intro h
    obtain ⟨v,_,_,f,y⟩ := h.1 (fun _ => True) (fun _ => trivial) () true trivial trivial rfl
    have d : true = false := (show true = v from f true rfl).trans y
    cases d

end Align62

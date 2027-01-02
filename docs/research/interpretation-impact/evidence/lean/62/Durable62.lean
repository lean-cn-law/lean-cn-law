import Closed62
/-!
Semantic weakness for an exact observation is different from weakness for
a sufficient premise. A future, stronger grant may eliminate a required
witness. We characterize the greatest premise safe under every positive
refinement within a fixed observation language and fixed family of pools.
-/
namespace Durable62
open Core62 Isolation62 Weak62 Release62 PeerC62 Closed62
variable {W G K : Type} {A : (W → Prop) → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop} {p : W → Prop}
def Uniform (A : (W → Prop) → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (p : W → Prop) :=
  ∀ r, Up e r → Sub r p → ∀ X, A X → Hit X r → Exact X r q o
def Check (A : (W → Prop) → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (v : W) :=
  ∀ X, A X → X v → Exact X (Follows e v) q o
def Guard (A : (W → Prop) → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (w : W) :=
  ∀ v, Follows e w v → Check A e q o v

theorem principal_up (w : W) : Up e (Follows e w) :=
  fun _ _ h z k t => h k (z k t)
theorem guard_up : Up e (Guard A e q o) :=
  fun _ _ h z v b => z v (fun k a => b k (h k a))

theorem uniform_iff (inc : Up e p) :
    Uniform A e q o p ↔ Sub p (Guard A e q o) := by
  constructor
  · intro h w a v le X x z
    have pass := inc w v le a
    exact h _ (principal_up _) (fun t b => inc v t b pass) X x ⟨v,z,fun _ u => u⟩
  · intro sub r ru rp X x live g
    obtain ⟨w,z,ok⟩ := live
    constructor
    · intro k
      obtain ⟨v,hv,b,c⟩ := (sub w (rp w ok) w (fun _ u => u) X x z g).mp k
      exact ⟨v,hv,ru w v b ok,c⟩
    · rintro ⟨v,hv,b,c⟩
      exact (sub v (rp v b) v (fun _ u => u) X x hv g).mpr ⟨v,hv,fun _ u => u,c⟩

theorem certified : Uniform A e q o (Guard A e q o) :=
  (uniform_iff guard_up).mpr fun _ h => h

theorem exists_iff :
    (∃ p, Up e p ∧ Live A p ∧ Uniform A e q o p) ↔ Live A (Guard A e q o) := by
  constructor
  · rintro ⟨p,h,⟨X,x,w,z,s⟩,ok⟩
    exact ⟨X,x,w,z,(uniform_iff h).mp ok w s⟩
  · exact fun h => ⟨_,guard_up,h,certified⟩

theorem chain : Sub (Solo A e q o) (Guard A e q o) ∧ Sub (Guard A e q o) (Core A e q o) := by
  constructor
  · intro w s v a X x z g
    have b := s v ⟨X,x,z⟩ a
    constructor
    · exact fun k => ⟨v,z,fun _ u => u,(b g).mp k⟩
    · rintro ⟨u,i,h,k⟩
      exact (s u ⟨X,x,i⟩ (fun j t => h j (a j t)) g).mpr k
  · exact greatest ((postfixed guard_up).mpr (certified _ guard_up (fun _ z => z)))

/-- It suffices to check positive conjunction refinements. Composing with
the old evidence is essential: a new conjunction must not forget old facts. -/
theorem conjunctive (inc : Up e p) :
    Uniform A e q o p ↔
      ∀ s X, A X → Hit X (fun w => p w ∧ Pass e s w) →
        Exact X (fun w => p w ∧ Pass e s w) q o := by
  constructor
  · exact fun h s => h _ (fun w v le a =>
      ⟨inc w v le a.1,fun k t => le k (a.2 k t)⟩) (fun _ z => z.1)
  · intro h
    apply (uniform_iff inc).mpr
    intro w b v le X x z
    let s := fun k => e k v
    have pv := inc w v le b
    have same : (fun t => p t ∧ Pass e s t) = Follows e v := by
      exact funext fun t => propext ⟨fun y => y.2,fun y => ⟨inc v t y pv,y⟩⟩
    have g := h s X x ⟨v,z,pv,fun _ u => u⟩
    rw [same] at g
    exact g

/-- Adding admissible pools can only remove post-fixed points. -/
theorem family {B : (W → Prop) → Prop} (more : Sub A B) :
    Sub (Core B e q o) (Core A e q o) ∧ Sub (Guard B e q o) (Guard A e q o) := by
  constructor
  · exact greatest (fun w a v b X x => (congrFun fixed w).mp a v b X (more X x))
  · exact fun w a v b X x => a v b X (more X x)

end Durable62

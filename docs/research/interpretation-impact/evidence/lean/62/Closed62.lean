import Core62
/-!
When compatibility admits isolation, there is a closed form. The largest
no-extra predicate either works before evidence or any surviving world
has to restore the full answer set on its own. No iteration is then needed.
-/
namespace Closed62
open Core62 Isolation62 Weak62 Release62
variable {W G K : Type} {A : (W → Prop) → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop} {p : W → Prop}
def InScope (A : (W → Prop) → Prop) (w : W) := ∃ X, A X ∧ X w
def Envelope (A : (W → Prop) → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) := Pos (InScope A) e (Safe q o)
def Solo (A : (W → Prop) → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) :=
  Pos (InScope A) e (fun w => ∀ g, o g ↔ q g w)

theorem solo : Sub (Solo A e q o) (Core A e q o) := by
  apply greatest
  intro w h v inc X a x
  have eq := h v ⟨X,a,x⟩ inc
  exact ⟨fun g t => (eq g).mpr t,fun g t => ⟨v,x,
     fun y m n => h y m (fun k b => n k (inc k b)),(eq g).mp t⟩⟩

theorem envelope : Sub (Core A e q o) (Envelope A e q o) := by
  intro w h v a inc
  obtain ⟨X,x,z⟩ := a
  exact ((congrFun fixed w).mp h v inc X x z).1

theorem env_up : Up e (Envelope A e q o) :=
  fun _ _ le h v a b => h v a (fun k z => b k (le k z))

theorem prior_max : Prior A (Envelope A e q o) q o ↔ AllLive A (Core A e q o) := by
  constructor
  · intro h
    exact prior.mp ⟨_,env_up,h⟩
  · intro a X x
    obtain ⟨w,z,hw⟩ := a X x
    refine ⟨⟨w,z,envelope _ hw⟩,fun g => ⟨?_,?_⟩⟩
    · intro t
      obtain ⟨v,y,b,c⟩ := (certified X x (a X x) g).mp t
      exact ⟨v,y,envelope _ b,c⟩
    · rintro ⟨v,y,b,c⟩
      exact b v ⟨X,x,y⟩ (fun _ z => z) g c

theorem wide (h : Prior A (Envelope A e q o) q o) :
    Core A e q o = Envelope A e q o := by
  have g : Sub (Envelope A e q o) (Core A e q o) :=
    greatest ((postfixed env_up).mpr (fun X x _ => (h X x).2))
  exact funext fun w => propext ⟨envelope _,g w⟩

theorem narrow (c : Criterion A (Core A e q o)) (h : ¬Prior A (Envelope A e q o) q o) :
    Core A e q o = Solo A e q o := by
  have single : Isolates A (Core A e q o) := c.resolve_left (fun t => h (prior_max.mpr t))
  refine funext (fun w => propext ⟨?_,solo w⟩)
  intro a v x le g
  have inside := up w v le a
  obtain ⟨X,y,z,only⟩ := single v ⟨inside,x⟩
  have b := certified X y ⟨v,z,inside⟩ g
  constructor
  · intro t
    obtain ⟨u,i,j,k⟩ := b.mp t
    exact (only u i j) ▸ k
  · exact fun t => b.mpr ⟨v,z,inside,t⟩

theorem bracket_formula {I : Type} (L U : W → Prop) (F : I → W → Prop)
    (e : K → W → Prop) (q : G → W → Prop) (o : G → Prop) :
    let a := PeerC62.Fits L U F
    (Prior a (Envelope a e q o) q o ∧ Core a e q o = Envelope a e q o) ∨
    (¬Prior a (Envelope a e q o) q o ∧ Core a e q o = Solo a e q o) := by
  dsimp only
  by_cases h : Prior (PeerC62.Fits L U F)
      (Envelope (PeerC62.Fits L U F) e q o) q o
  · exact .inl ⟨h,wide h⟩
  · exact .inr ⟨h,narrow (bracket _) h⟩

end Closed62

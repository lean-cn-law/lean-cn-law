import Isolation62
import Weak62
/-!
Semantic weakest positive observations, with arbitrary coupling of admissible
pools. A condition constrains which worlds survive. It is not a warrant to
assert the condition as fact. Unlimited positive disjunctions/conjunctions
are admitted here. Finite syntax needs separate representability evidence.
-/
namespace Core62
open Isolation62 Weak62 Release62 PeerC62
variable {W G K : Type} {A : (W → Prop) → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop} {p r : W → Prop}

def Up (e : K → W → Prop) (p : W → Prop) := ∀ w v, Follows e w v → p w → p v
def Safe (q : G → W → Prop) (o : G → Prop) (v : W) := ∀ g, q g v → o g

def Step (A : (W → Prop) → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (r : W → Prop) (w : W) :=
  ∀ v, Follows e w v → ∀ X, A X → X v →
    Safe q o v ∧ ∀ g, o g → Hit X (fun t => r t ∧ q g t)

def Core (A : (W → Prop) → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (w : W) :=
  ∃ r, Sub r (Step A e q o r) ∧ r w

theorem step_mono (pr : Sub p r) : Sub (Step A e q o p) (Step A e q o r) := by
  intro w h v inc X a x
  have b := h v inc X a x
  refine ⟨b.1,fun g og => ?_⟩
  obtain ⟨t,tX,tp,qt⟩ := b.2 g og
  exact ⟨t,tX,pr t tp,qt⟩

theorem step_up : Up e (Step A e q o r) :=
  fun _ _ le h v ev => h v (fun k a => ev k (le k a))

theorem greatest (h : Sub p (Step A e q o p)) : Sub p (Core A e q o) :=
  fun _ z => ⟨p,h,z⟩

theorem fixed : Core A e q o = Step A e q o (Core A e q o) := by
  have a : Sub (Core A e q o) (Step A e q o (Core A e q o)) := by
    rintro w ⟨r,h,x⟩
    exact step_mono (greatest h) w (h w x)
  exact funext fun w => propext ⟨a w, greatest (step_mono a) w⟩

theorem up : Up e (Core A e q o) := by
  rw [fixed]
  exact step_up

theorem postfixed (inc : Up e p) :
    Sub p (Step A e q o p) ↔ ∀ X, A X → Hit X p → Exact X p q o := by
  constructor
  · intro h X x live g
    obtain ⟨w,z,ok⟩ := live
    refine ⟨(h w ok w (fun _ u => u) X x z).2 g,?_⟩
    rintro ⟨v,vx,hv,qv⟩
    exact (h v hv v (fun _ u => u) X x vx).1 g qv
  · intro h w a v le X x z
    have hv := inc w v le a
    have eq := h X x ⟨v,z,hv⟩
    exact ⟨fun g t => (eq g).mpr ⟨v,z,hv,t⟩,fun g => (eq g).mp⟩

theorem top (inc : Up e p) (ok : Seen A p q o) : Sub p (Core A e q o) :=
  greatest ((postfixed inc).mpr ok.2)

theorem certified : ∀ X, A X → Hit X (Core A e q o) → Exact X (Core A e q o) q o :=
  (postfixed up).mp (fun _ a => (congrFun fixed _).mp a)

theorem enough :
    (∃ p, Up e p ∧ Seen A p q o) ↔ Live A (Core A e q o) := by
  constructor
  · rintro ⟨p,inc,h⟩
    obtain ⟨X,x,w,z,rw⟩ := h.1
    exact ⟨X,x,w,z,top inc h _ rw⟩
  · exact fun live => ⟨_,up,live,certified⟩

theorem prior :
    (∃ p, Up e p ∧ Prior A p q o) ↔ AllLive A (Core A e q o) := by
  constructor
  · rintro ⟨p,inc,h⟩ X x
    obtain ⟨w,z,rw⟩ := (h X x).1
    have b := greatest ((postfixed inc).mpr (show ∀ Y, A Y → Hit Y p → Exact Y p q o from
      fun Y y _ => (h Y y).2))
    exact ⟨w,z,b _ rw⟩
  · exact fun live => ⟨_,up,fun X x => ⟨live X x, certified X x (live X x)⟩⟩

theorem represent :
    Up e p ↔ ∃ options : (K → Prop) → Prop, ∀ w, p w ↔ ∃ s, options s ∧ Pass e s w := by
  constructor
  · intro inc
    refine ⟨fun s => ∃ v, p v ∧ s = (fun k => e k v),fun w => ⟨?_,?_⟩⟩
    · exact fun x => ⟨_,⟨w,x,rfl⟩,fun _ a => a⟩
    · rintro ⟨s,⟨v,z,rfl⟩,go⟩
      exact inc v w go z
  · rintro ⟨opts,c⟩ w v le a
    obtain ⟨s,o,t⟩ := (c w).mp a
    exact (c v).mpr ⟨s,o,fun k h => le k (t k h)⟩

/-- Finite disjunction indexed by the retained rows, with all true tests of
each row as one finite conjunctive clause. Duplicate labels are harmless. -/
theorem finite_formula (inc : Up e p) (worlds : List W) (tests : List K)
    (allW : ∀ w, w ∈ worlds) (allK : ∀ k, k ∈ tests) (w : W) :
    p w ↔ ∃ v ∈ worlds, p v ∧ ∀ k ∈ tests, e k v → e k w :=
  ⟨fun h => ⟨w,allW _,h,fun _ _ a => a⟩, by
    rintro ⟨v,_,x,y⟩
    exact inc v w (fun k => y k (allK k)) x⟩

end Core62

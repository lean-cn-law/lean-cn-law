import Isolation62
import Plans62
/-!
The split reduces the number of logical modes from arbitrary assignments of
heads to two. The proof does not imply a runtime ratio or short check lists.
-/
namespace Two62
open PeerC62 Release62 After62 Plans62
variable {W I K G : Type} {L U : W → Prop} {F : I → W → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop} {s : K → Prop}

def Each (U : W → Prop) (e : K → W → Prop) (q : G → W → Prop) (o : G → Prop)
    (s : K → Prop) :=
  Feasible U e s ∧ ∀ w, U w → Pass e s w → ∀ g, o g ↔ q g w

theorem two (hu : Fits L U F U) :
    Post L U F e q o s ↔ Ready L U F e q o s ∨ Each U e q o s := by
  have equ : Isolation62.Live (Fits L U F) (Pass e s) ↔ Feasible U e s := by
    constructor
    · rintro ⟨X,hx,w,hw,h⟩
      exact ⟨w,hx.2.1 w hw,h⟩
    · exact fun h => ⟨U,hu,h⟩
  have direct : Isolation62.Seen (Fits L U F) (Pass e s) q o ↔ Post L U F e q o s :=
    and_congr equ Iff.rfl
  have pt : Isolation62.Point (Fits L U F) (Pass e s) q o ↔ Each U e q o s := by
    constructor
    · exact fun h => ⟨equ.mp h.1,fun w u hp => h.2 w ⟨hp,U,hu,u⟩⟩
    · rintro ⟨h,a⟩
      refine ⟨equ.mpr h,?_⟩
      rintro w ⟨hp,X,hx,v⟩
      exact a w (hx.2.1 w v) hp
  rw [← direct,Isolation62.split ⟨U,hu⟩ (Isolation62.bracket _) q o,pt]
  rfl

def Strict (U : W → Prop) (e : K → W → Prop) (q : G → W → Prop)
    (o : G → Prop) (s : K → Prop) :=
  ∀ w, U w → Pass e s w → ∀ g, o g ↔ q g w

theorem point_min :
    Min (Each U e q o) s ↔ Min (Strict U e q o) s ∧ Feasible U e s := by
  constructor
  · rintro ⟨⟨⟨w,hw,p⟩,h⟩,m⟩
    refine ⟨⟨h,fun t a b => m t a ⟨⟨w,hw,?_⟩,b⟩⟩,⟨w,hw,p⟩⟩
    exact fun k v => p k (a k v)
  · rintro ⟨⟨h,m⟩,live⟩
    exact ⟨⟨live,h⟩,fun v a b => m v a b.2⟩

def Candidates (L U : W → Prop) (F : I → W → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (s : K → Prop) :=
  (Min (NoExtra U e q o) s ∧ Retain L U F e q o s) ∨
  (Min (Strict U e q o) s ∧ Feasible U e s)

theorem made (hu : Fits L U F U) (v : Candidates L U F e q o s) : Post L U F e q o s :=
  (two hu).mpr (v.imp (fun a => ((minimal hu).mpr a).1) (fun b => (point_min.mpr b).1))

theorem dominated (ks : List K) (all : ∀ i, i ∈ ks) (hu : Fits L U F U)
    (h : Post L U F e q o s) : ∃ t, Candidates L U F e q o t ∧ Sub t s := by
  rcases (two hu).mp h with a|b
  · obtain ⟨t,m,lt⟩ := finite_min ks all _ a
    exact ⟨t,.inl ((minimal hu).mp m),lt⟩
  · obtain ⟨t,m,lt⟩ := finite_min ks all _ b
    exact ⟨t,.inr (point_min.mp m),lt⟩

theorem minimal_iff (ks : List K) (all : ∀ i, i ∈ ks) (hu : Fits L U F U) :
    Min (Post L U F e q o) s ↔ Min (Candidates L U F e q o) s := by
  constructor
  · rintro ⟨p,m⟩
    refine ⟨?_,fun t l h => m t l (made hu h)⟩
    rcases (two hu).mp p with a|b
    · exact .inl ((minimal hu).mp ⟨a,fun t l h => m t l ((two hu).mpr (.inl h))⟩)
    · exact .inr (point_min.mp ⟨b,fun t l h => m t l ((two hu).mpr (.inr h))⟩)
  · rintro ⟨p,m⟩
    refine ⟨made hu p,fun t l h => ?_⟩
    obtain ⟨v,hv,b⟩ := dominated ks all hu h
    exact fun k a => b k (m v (fun j x => l j (b j x)) hv k a)

theorem min_budget (ks : List K) (all : ∀ i, i ∈ ks) (hu : Fits L U F U)
    (cost : (K → Prop) → Nat) (inc : ∀ a b, Sub a b → cost a ≤ cost b) (b : Nat) :
    (∃ t, Post L U F e q o t ∧ cost t ≤ b) ↔
      (∃ t, Min (Candidates L U F e q o) t ∧ cost t ≤ b) := by
  constructor
  · rintro ⟨t,p,c⟩
    obtain ⟨v,m,l⟩ := finite_min ks all _ p
    exact ⟨v,(minimal_iff ks all hu).mp m,Nat.le_trans (inc _ _ l) c⟩
  · rintro ⟨v,m,c⟩
    exact ⟨v, made hu m.1,c⟩
end Two62

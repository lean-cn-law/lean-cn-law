import Optimal62
import After62
/-!
Correctness of the search over all support assignments. Distinct from a
minimal conjunction under semantic entailment; the order here is inclusion.
-/
namespace Plans62
open Release62 After62 PeerC62
variable {W I K G : Type} {L U : W → Prop} {F : I → W → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop} {s : K → Prop}

theorem finite_min (ks : List K) (all : ∀ k, k ∈ ks) (P : (K → Prop) → Prop) (h : P s) :
    ∃ t, Min P t ∧ Sub t s := by
  classical
  let db : (K → Bool) → Prop := fun x => P (fun k => x k = true)
  let y : K → Bool := fun k => decide (s k)
  have ys : (fun k => y k = true) = s := by funext k; simp [y]
  have dy : db y := by unfold db; rw [ys]; exact h
  obtain ⟨x,m,_,lt⟩ := (Optimal62.finite ks all db (fun _ => False)).2 y dy
    (by intro k a; cases a)
  refine ⟨fun k => x k = true, ⟨m.1, ?_⟩, ?_⟩
  · intro t tt pt
    let z : K → Bool := fun k => decide (t k)
    have zz : (fun k => z k = true) = t := by funext k; simp [z]
    have dz : db z := by unfold db; rw [zz]; exact pt
    rw [← zz] at tt ⊢
    exact m.2.2 z dz (by intro _ a; cases a) tt
  · rw [← ys]
    exact lt

def Scanned (L U : W → Prop) (F : I → W → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (s : K → Prop) :=
  ∃ d, Min (Top U e q o d) s ∧ Bottom L U F e q o d s

theorem sound (hu : Fits L U F U) (h : Scanned L U F e q o s) : Post L U F e q o s := by
  obtain ⟨d,a,b⟩ := h
  exact (branches hu).mpr ⟨d,a.1,b⟩

theorem beneath (ks : List K) (all : ∀ k, k ∈ ks) (hu : Fits L U F U)
    (h : Post L U F e q o s) : ∃ t, Scanned L U F e q o t ∧ Sub t s := by
  obtain ⟨d,up,dn⟩ := (branches hu).mp h
  obtain ⟨v,m,l⟩ := finite_min ks all _ up
  exact ⟨v,⟨d,m,bottom_down hu l dn⟩,l⟩

theorem exact_min (ks : List K) (all : ∀ k, k ∈ ks) (hu : Fits L U F U) :
    Min (Post L U F e q o) s ↔ Min (Scanned L U F e q o) s := by
  constructor
  · intro m
    exact ⟨prune hu m, fun v h hv => m.2 v h (sound hu hv)⟩
  · rintro ⟨ok,m⟩
    refine ⟨sound hu ok,?_⟩
    intro v h hv
    obtain ⟨w,ok',le⟩ := beneath ks all hu hv
    exact fun k x => le k (m w (fun i a => h i (le i a)) ok' k x)

/-- A decision version covers infeasible and zero-cost instances without a sentinel. -/
theorem budget (ks : List K) (all : ∀ k, k ∈ ks) (hu : Fits L U F U)
    (cost : (K → Prop) → Nat) (inc : ∀ a b, Sub a b → cost a ≤ cost b) (b : Nat) :
    (∃ t, Post L U F e q o t ∧ cost t ≤ b) ↔
      (∃ t, Min (Scanned L U F e q o) t ∧ cost t ≤ b) := by
  constructor
  · rintro ⟨t,a,h⟩
    obtain ⟨v,m,l⟩ := finite_min ks all _ a
    exact ⟨v,(exact_min ks all hu).mp m,Nat.le_trans (inc _ _ l) h⟩
  · rintro ⟨t,a,h⟩
    exact ⟨t,(exact_min ks all hu).mpr a |>.1,h⟩

def DeleteOne (P : (K → Prop) → Prop) (s : K → Prop) :=
  P s ∧ ∀ k, s k → ¬P (fun j => s j ∧ j ≠ k)

theorem deletion (hu : Fits L U F U) :
    DeleteOne (Ready L U F e q o) s ↔ Min (Ready L U F e q o) s := by
  constructor
  · rintro ⟨h,no⟩
    refine ⟨h,fun t lt ht k sk => ?_⟩
    apply Classical.byContradiction
    intro miss
    apply no k sk
    apply between hu _ _ ht h
    · exact fun _ _ hp i t' => hp i ⟨lt i t',fun eq => miss (eq ▸ t')⟩
    · exact fun _ _ hp i v => hp i v.1
  · rintro ⟨r,m⟩
    refine ⟨r, fun k h a => ?_⟩
    exact (m (fun j => s j ∧ j ≠ k) (fun _ v => v.1) a k h).2 rfl
end Plans62

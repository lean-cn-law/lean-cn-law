import Converge62
/-!
Every finite stage gives an upper bound. What survives all finite stages
need not be a fixed point: the answer witnesses can change at every step.
The exact missing condition quantifies over whole admissible pools.
-/
namespace Compact62
open Core62 Converge62 Isolation62 Release62 PeerC62
variable {W G K : Type} {A : (W → Prop) → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop}
def Limit (A : (W → Prop) → Prop) (e : K → W → Prop) (q : G → W → Prop)
    (o : G → Prop) (w : W) := ∀ n, Stage A e q o n w
def Persistent (A : (W → Prop) → Prop) (e : K → W → Prop) (q : G → W → Prop)
    (o : G → Prop) :=
  ∀ X, A X → Hit X (Limit A e q o) →
    ∀ g, o g → Hit X (fun t => Limit A e q o t ∧ q g t)

theorem limit_iff : Limit A e q o = Core A e q o ↔ Persistent A e q o := by
  constructor
  · intro h
    unfold Persistent
    rw [h]
    exact fun X x t g => (certified X x t g).mp
  · intro h
    have le : Sub (Limit A e q o) (Core A e q o) := by
      apply greatest
      intro w hw v inc X a z
      have lim : Limit A e q o v := fun n => closed n _ _ inc (hw n)
      exact ⟨(hw 1 v inc X a z).1,h X a ⟨v,z,lim⟩⟩
    exact funext fun w => propext ⟨le w, fun b n => upper n w b⟩

theorem earlier {w : W} {m n : Nat} (h : m ≤ n) (x : Stage A e q o n w) :
    Stage A e q o m w := by
  induction h with
  | refl => exact x
  | step _ ih => exact ih (down _ w x)

/-- Among finitely many alternatives at least one must survive all stages. -/
theorem finite_choice (vs : List W) (P : W → Prop)
    (h : ∀ n, ∃ v ∈ vs, P v ∧ Stage A e q o n v) :
    ∃ v, P v ∧ Limit A e q o v := by
  induction vs with
  | nil =>
    obtain ⟨_,u,_⟩ := h 0
    simp at u
  | cons w ws ih =>
    by_cases ok : ∀ n, P w ∧ Stage A e q o n w
    · exact ⟨w,(ok 0).1,fun n => (ok n).2⟩
    obtain ⟨m,bad⟩ := Classical.not_forall.mp ok
    apply ih
    intro n
    obtain ⟨v,hv,a,b⟩ := h (n+m)
    rcases List.mem_cons.mp hv with rfl|z
    · exact False.elim (bad ⟨a,earlier (by omega) b⟩)
    · exact ⟨v,z,a,earlier (by omega) b⟩

/-- Only the witnesses relevant to each live pool and required answer need
a finite cofinal cover. Global finiteness of the legal universe is unnecessary. -/
def Local (A : (W → Prop) → Prop) (e : K → W → Prop) (q : G → W → Prop)
    (o : G → Prop) :=
  ∀ X, A X → Hit X (Limit A e q o) → ∀ g, o g →
    ∃ vs : List W, ∀ w, X w → q g w →
      ∃ v ∈ vs, X v ∧ q g v ∧ Weak62.Follows e w v

theorem local_convergence (h : Local A e q o) : Limit A e q o = Core A e q o := by
  apply limit_iff.mpr
  intro X a live g t
  obtain ⟨vs,r⟩ := h X a live g t
  obtain ⟨w,x,l⟩ := live
  have nstep (n : Nat) : ∃ v ∈ vs, (X v ∧ q g v) ∧ Stage A e q o n v := by
    obtain ⟨y,z,sy,qy⟩ := (l (n+1) w (fun _ z => z) X a x).2 g t
    obtain ⟨v,hv,xx,qq,le⟩ := r y z qy
    exact ⟨v,hv,⟨xx,qq⟩,closed n y v le sy⟩
  obtain ⟨v,⟨z,u⟩,l'⟩ := finite_choice vs _ nstep
  exact ⟨v,z,l',u⟩

theorem sandwich {r : W → Prop} (low : Sub r (Step A e q o r))
    (n : Nat) : Sub r (Core A e q o) ∧ Sub (Core A e q o) (Stage A e q o n) :=
  ⟨greatest low,upper n⟩
end Compact62

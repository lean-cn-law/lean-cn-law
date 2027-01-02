import Obligation637
import SequenceAudit
namespace Audit46
open Joint637
variable {X A W E V : Type} (f : Packet X A W E V)

-- Keep history and nonemptiness mandatory independently of which rows
-- are selected. Outside the table a probe gives no information.
def panel : Screen (Policy.Plan E V × Nat) W where
  D := fun _ => Policy.live f.history = true ∧ ∃ w, w ∈ f.rows
  target := fun z => exactPlan f z.1 z.2
  probe := fun z w => w ∈ f.rows → holds (tab f) w z.1 z.2

theorem benign (c : Evidence f) (s : Pick W) : (panel f).harmless s := by
  intro z _ h w _ hw
  exact ((fixed f c z.1 z.2).mp h).2.2 w hw

theorem tests (c : Evidence f) (s : Pick W) :
    (panel f).exactOn s ↔ (panel f).counter.covers s :=
  ((panel f).transpose s).trans (and_iff_right (benign f c s))

theorem cheapest (c : Evidence f) (s : Pick W) (allow : Pick W → Prop)
    (fee : Pick W → Nat) :
    (panel f).least s allow fee ↔ allow s ∧ (panel f).exactOn s ∧
      ∀ t, allow t → fee t < fee s → ∃ z, (panel f).counter.missed t z := by
  rw [Screen.least_iff,Need.optimal_iff,tests f c]
  simp only [benign f c,and_true]

def selected (keep : W → Bool) : Pick W := fun w => keep w = true

-- cap and validity are still those of the original packet. Enabling this
-- optimization requires both a nonempty selection and a coverage proof.
theorem cutRelease (c : Evidence f) (keep : W → Bool)
    (ne : ∃ w, w ∈ f.rows.filter keep) (safe : (panel f).counter.covers (selected keep))
    (p : Policy.Plan E V) (b : Nat) :
    Policy.release (tab f) f.history (f.rows.filter keep) p b ↔ exactPlan f p b := by
  constructor
  · rintro ⟨ok,_,done⟩
    obtain ⟨w,hw⟩ := ne
    apply ((tests f c _).mpr safe (p,b) ⟨ok,w,(List.mem_filter.mp hw).1⟩).mp
    exact fun i k hi => done i (List.mem_filter.mpr ⟨hi,k⟩)
  · intro h
    obtain ⟨ok,_,done⟩ := (fixed f c p b).mp h
    exact ⟨ok,ne,fun i hi => done i (List.mem_filter.mp hi).1⟩

variable [DecidableEq V] [Inhabited V]
def short (keep : W → Bool) := first
  (fun b => Policy.live f.history && Policy.can (tab f) (f.rows.filter keep) b) (cap f)

theorem samePrice (c : Evidence f) (keep : W → Bool)
    (ne : ∃ w, w ∈ f.rows.filter keep) (safe : (panel f).counter.covers (selected keep)) :
    short f keep = quote f := by
  have eq : (fun b => Policy.live f.history && Policy.can (tab f) (f.rows.filter keep) b)
      = accepted f := by
    funext b
    have h : (Policy.live f.history && Policy.can (tab f) (f.rows.filter keep) b) = true ↔
        accepted f b = true := by
      rw [budget f c]
      simp only [← cutRelease f c keep ne safe,Policy.bridge_release,Bool.and_eq_true,Policy.live_iff,
        ne,true_and]
    exact Bool.eq_iff_iff.mpr h
  unfold short quote
  rw [eq]

def fast (keep : W → Bool) (t : Schedule X A W E V) : Horizon.Game :=
  match short f keep with
  | some a => .pay a (compile t)
  | none => .dead

theorem auditedOptimum (c : Evidence f) (keep : W → Bool)
    (ne : ∃ w, w ∈ f.rows.filter keep) (safe : (panel f).counter.covers (selected keep))
    (t : Schedule X A W E V) (later : anchored t) (s n : Nat) :
    Horizon.value s (fast f keep t) = some n ↔
      (∃ p, works p s n (.review f t)) ∧ ∀ k, (∃ p, works p s k (.review f t)) → n ≤ k := by
  unfold fast
  rw [samePrice f c keep ne safe]
  have h := optimum (.review f t) ⟨c,later⟩ s n
  cases e : quote f <;> simpa only [compile,e] using h

end Audit46

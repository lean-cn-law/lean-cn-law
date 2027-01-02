import Session

namespace Carry
variable {E W V : Type}

-- Each source identity includes an evidence incarnation. keep is a
-- certified edge, not merely equality of the endpoints.
def next (held keep fresh : E → Prop) (i : E) :=
  fresh i ∨ (keep i ∧ held i)

theorem one_step (held keep fresh : E → Prop) (i : E)
    (revoked : ¬keep i) : next held keep fresh i ↔ fresh i := by
  simp [next,revoked]

theorem sound (held keep fresh oldOK newOK : E → Prop)
    (basis : ∀ i, held i → oldOK i)
    (edge : ∀ i, keep i → oldOK i → newOK i)
    (issue : ∀ i, fresh i → newOK i) :
    ∀ i, next held keep fresh i → newOK i := by
  rintro i (h|⟨k,h⟩)
  · exact issue i h
  · exact edge i k (basis i h)

-- If all that survives is that every held item was good, no weaker
-- edge rule suffices uniformly over possible holdings at this transition.
theorem edge_iff (keep oldOK newOK : E → Prop) :
    (∀ i, keep i → oldOK i → newOK i) ↔
    ∀ held : E → Prop, (∀ i, held i → oldOK i) →
      ∀ i, next held keep (fun _ => False) i → newOK i := by
  constructor
  · intro step held h
    exact sound held keep _ oldOK newOK h step (fun _ no => False.elim no)
  · intro allOK i k h
    exact allOK oldOK (fun _ a => a) i (.inr ⟨k,h⟩)

def replay (i : E) (held : Prop) : List ((E → Prop) × (E → Prop)) → Prop
  | [] => held
  | (keep,fresh) :: tail => replay i (fresh i ∨ (keep i ∧ held)) tail

theorem once_lost (i : E) (held : Prop) (ev : List ((E → Prop) × (E → Prop)))
    (lost : ¬held) (noIssue : ∀ a ∈ ev, ¬ a.2 i) : ¬ replay i held ev := by
  induction ev generalizing held with
  | nil => exact lost
  | cons a t ih =>
    rcases a with ⟨k,f⟩
    rw [replay]
    apply ih
    · rintro (h|h)
      · exact noIssue (k,f) (by simp) h
      · exact lost h.2
    · exact fun a h => noIssue a (List.mem_cons_of_mem _ h)

def restrict (m : Policy.Model W E V) (held : E → Bool) : Policy.Model W E V :=
  {m with menu := m.menu.filter held}

theorem enough (m : Policy.Model W E V) (held : E → Bool) (d : List W) :
    Policy.separates (restrict m held) d ↔
      ∀ x ∈ d, ∀ y ∈ d, m.target x ≠ m.target y →
        ∃ e ∈ m.menu, held e = true ∧ m.read x e ≠ m.read y e := by
  simp only [Policy.separates,restrict,List.mem_filter]
  constructor
  · intro h x a y b ne
    obtain ⟨e,⟨c,t⟩,v⟩ := h x a y b ne
    exact ⟨e,c,t,v⟩
  · intro h x a y b ne
    obtain ⟨e,c,t,v⟩ := h x a y b ne
    exact ⟨e,⟨c,t⟩,v⟩

theorem executable [DecidableEq V] [Inhabited V]
    (m : Policy.Model W E V) (held : E → Bool) (d : List W) (checks : List Bool)
    (c : Nat) (bounded : ∀ e ∈ m.menu, m.price e ≤ c) :
    (∃ p, Policy.release (restrict m held) checks d p (d.length * c)) ↔
      (∀ a ∈ checks, a = true) ∧ (∃ x, x ∈ d) ∧
      ∀ x ∈ d, ∀ y ∈ d, m.target x ≠ m.target y →
        ∃ e ∈ m.menu, held e = true ∧ m.read x e ≠ m.read y e := by
  have cap : ∀ e ∈ (restrict m held).menu, m.price e ≤ c :=
    fun e h => bounded e (List.mem_filter.mp h).1
  rw [Policy.bridge_release, Policy.boundary _ _ _ cap,enough]

-- One registry row per real billable identity. Duplication is a
-- provenance error, not another independent supplier.
def bill (fee : E → Nat) (used : E → Bool) (pool : List E) :=
  (pool.map (fun i => if used i then fee i else 0)).sum

theorem shared (fee : E → Nat) (a b : E → Bool) (pool : List E) :
    bill fee (fun i => a i || b i) pool + bill fee (fun i => a i && b i) pool =
      bill fee a pool + bill fee b pool := by
  induction pool with
  | nil => rfl
  | cons x xs ih =>
    simp only [bill,List.map_cons,List.sum_cons] at *
    rcases Bool.eq_false_or_eq_true (a x) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (b x) with hb | hb <;> simp [ha,hb] at ih ⊢ <;> omega

theorem pool_monotone (fee : E → Nat) (a b : E → Bool) (pool : List E)
    (sub : ∀ x, a x = true → b x = true) : bill fee a pool ≤ bill fee b pool := by
  induction pool with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [bill,List.map_cons,List.sum_cons] at *
    apply Nat.add_le_add _ ih
    by_cases h : a x = true
    · simp [h,sub x h]
    · simp [h]
end Carry

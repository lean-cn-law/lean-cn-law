import Link

/- Post-reveal diagnostic. W can already be the subtype of admissible
   worlds. This file does not run inside the sealed predictor. -/
namespace OpenExt
variable {W : Type}

def Residual (core gate : W → Prop) (x : W) := core x ∧ ¬ gate x
def extend (core gate extra : W → Prop) (x : W) := core x ∧ (gate x ∨ extra x)

theorem agree_iff (core gate f g seen : W → Prop) :
    (∀ x, seen x → (extend core gate f x ↔ extend core gate g x)) ↔
    (∀ x, seen x → Residual core gate x → (f x ↔ g x)) := by
  constructor
  · intro h x s hx
    simpa [extend,hx.1,hx.2] using h x s
  · intro h x s
    by_cases c : core x
    · by_cases b : gate x
      · simp [extend,c,b]
      · simpa [extend,c,b] using h x s ⟨c,b⟩
    · simp [extend,c]

theorem delete_iff (core gate extra : W → Prop) :
    (∀ x, extend core gate extra x ↔ core x) ↔
      (∀ x, Residual core gate x → extra x) := by
  have h := agree_iff core gate extra (fun _ => True) (fun _ => True)
  simpa only [extend, true_implies, or_true, and_true, iff_true] using h

/-- External evidence on residual cells, with an independently justified
    relation of directed transfer. Equality is a valid default. -/
def Mon (r : W → W → Prop) (f : W → Prop) :=
  ∀ x y, r x y → f x → f y
def Fits (r : W → W → Prop) (pos neg f : W → Prop) :=
  Mon r f ∧ (∀ x, pos x → f x) ∧ (∀ y, neg y → ¬ f y)
def Forced (r : W → W → Prop) (pos : W → Prop) (x : W) :=
  ∃ p, pos p ∧ r p x
def Possible (r : W → W → Prop) (neg : W → Prop) (x : W) :=
  ∀ q, neg q → ¬ r x q

variable {rel : W → W → Prop} {pos neg : W → Prop}

theorem exact_envelopes (refl : ∀ x, rel x x)
    (trans : ∀ x y z, rel x y → rel y z → rel x z)
    (ok : ∀ p q, pos p → neg q → ¬ rel p q) :
    Fits rel pos neg (Forced rel pos) ∧ Fits rel pos neg (Possible rel neg) ∧
    ∀ f, Fits rel pos neg f → ∀ x, (Forced rel pos x → f x) ∧ (f x → Possible rel neg x) := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · rintro x y xy ⟨p,h,px⟩
    exact ⟨p,h,trans p x y px xy⟩
  · intro x hx
    exact ⟨x,hx,refl x⟩
  · rintro y hy ⟨p,h,py⟩
    exact ok p y h hy py
  · intro x y xy h q hq yq
    exact h q hq (trans x y q xy yq)
  · intro x hx q hq
    exact ok x q hx hq
  · intro y hy possible
    exact possible y hy (refl y)
  · intro f hf x
    constructor
    · rintro ⟨p,h,px⟩
      exact hf.1 p x px (hf.2.1 p h)
    · exact fun fx q hq xq => hf.2.2 q hq (hf.1 x q xq fx)

theorem exists_iff (refl : ∀ x, rel x x)
    (trans : ∀ x y z, rel x y → rel y z → rel x z) :
    (∃ f, Fits rel pos neg f) ↔ (∀ p q, pos p → neg q → ¬ rel p q) :=
  ⟨fun ⟨_,h⟩ p q hp hq pq => h.2.2 q hq (h.1 p q pq (h.2.1 p hp)),
   fun ok => ⟨_,(exact_envelopes refl trans ok).1⟩⟩

/-- Necessary and sufficient external coverage for all admissible repairs
    to agree. Non-vacuity follows from ok and the attained endpoints. -/
theorem patch_iff (refl : ∀ x, rel x x)
    (trans : ∀ x y z, rel x y → rel y z → rel x z)
    (ok : ∀ p q, pos p → neg q → ¬ rel p q) (core gate : W → Prop) :
    (∀ f g, Fits rel pos neg f → Fits rel pos neg g →
      ∀ x, extend core gate f x ↔ extend core gate g x) ↔
    (∀ x, Residual core gate x → Possible rel neg x → Forced rel pos x) := by
  obtain ⟨lf,hf,between⟩ := exact_envelopes refl trans ok
  constructor
  · intro h x hx
    exact ((agree_iff core gate _ _ (fun _ => True)).mp
      (fun z _ => h _ _ hf lf z) x trivial hx).mp
  · intro h f g af ag x
    apply (agree_iff core gate f g (fun _ => True)).mpr _ x trivial
    intro z _ hz
    exact ⟨fun fz => (between g ag z).1 (h z hz ((between f af z).2 fz)),
           fun gz => (between f af z).1 (h z hz ((between g ag z).2 gz))⟩

theorem point_only (ok : ∀ x : W, pos x → ¬ neg x) (core gate : W → Prop) :
    (∀ f g, Fits Eq pos neg f → Fits Eq pos neg g →
      ∀ x, extend core gate f x ↔ extend core gate g x) ↔
    (∀ x, Residual core gate x → pos x ∨ neg x) := by
  rw [patch_iff (fun _ => rfl) (fun _ _ _ a b => a.trans b)
    (fun p _ hp hq pq => ok p hp (pq.symm ▸ hq))]
  constructor
  · intro h x hx
    by_cases n : neg x
    · exact Or.inr n
    · obtain ⟨p,hp,rfl⟩ := h x hx (fun _ h e => n (e.symm ▸ h))
      exact Or.inl hp
  · intro h x hx maybe
    exact ((h x hx).elim (fun p => ⟨x,p,rfl⟩) (fun n => False.elim (maybe x n rfl)))
end OpenExt

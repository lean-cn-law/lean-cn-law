namespace Frontier27
variable {K W Y : Type}
def sub (A B : K → Prop) := ∀ k, A k → B k
def mass (f : K → Bool) : List K → Nat
  | [] => 0
  | k::ks => mass f ks + if f k then 1 else 0

theorem weak (f g : K → Bool) (ks : List K) (h : ∀ i, f i = true → g i = true) :
    mass f ks ≤ mass g ks := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have t := h i
    unfold mass
    cases hf : f i <;> cases hg : g i <;> simp [hf,hg] at t ⊢ <;> omega

theorem strict (f g : K → Bool) (ks : List K) (h : ∀ i, f i = true → g i = true)
    (k : K) (m : k ∈ ks) (ng : g k = true) (nf : f k ≠ true) :
    mass f ks < mass g ks := by
  induction ks with
  | nil => contradiction
  | cons i l ih =>
    rcases List.mem_cons.mp m with rfl|hm
    · have h' := weak f g l h
      simp [mass,ng,nf]
      omega
    · have t := h i
      have v := ih hm
      unfold mass
      cases hf : f i <;> cases hg : g i <;> simp [hf,hg] at t ⊢ <;> omega

def critical (B : W → Prop) (s : W → K → Prop) (w : W) :=
  B w ∧ ∀ v, B v → sub (s v) (s w) → sub (s w) (s v)
def hazard (B : W → Prop) (s : W → K → Prop) (D : K → Prop) :=
  ∃ w, B w ∧ sub (s w) D

theorem descend (B : W → Prop) (s : W → K → Prop) (rank : W → Nat)
    (dec : ∀ x y, sub (s x) (s y) → ¬sub (s y) (s x) → rank x < rank y)
    (w : W) (hw : B w) : ∃ v, critical B s v ∧ sub (s v) (s w) := by
  by_cases h : ∀ v, B v → sub (s v) (s w) → sub (s w) (s v)
  · exact ⟨w,⟨hw,h⟩,fun _ a => a⟩
  · obtain ⟨x,b⟩ := Classical.not_forall.mp h
    have hx : B x := Classical.byContradiction fun m => b fun a => (m a).elim
    have t : sub (s x) (s w) := Classical.byContradiction fun m => b fun _ a => (m a).elim
    have lt := dec x w t (fun z => b (fun _ _ => z))
    obtain ⟨y,c,r⟩ := descend B s rank dec x hx
    exact ⟨y,c,fun k a => t k (r k a)⟩
termination_by rank w

def support (miss : W → K → Bool) (w : W) (k : K) := miss w k = true
theorem finiteFrontier (B : W → Prop) (f : W → K → Bool) (ks : List K)
    (all : ∀ k, k ∈ ks) (D : K → Prop) :
    hazard B (support f) D ↔ ∃ w, critical B (support f) w ∧ sub (support f w) D := by
  constructor
  · rintro ⟨w,b,h⟩
    have smaller : ∀ x y, sub (support f x) (support f y) →
        ¬sub (support f y) (support f x) → mass (f x) ks < mass (f y) ks := by
      intro x y le n
      obtain ⟨k,v⟩ := Classical.not_forall.mp n
      have p : support f y k := Classical.byContradiction fun a => v fun t => (a t).elim
      exact strict _ _ ks le k (all k) p (fun t => v (fun _ => t))
    obtain ⟨v,a,q⟩ := descend B (support f) (fun x => mass (f x) ks) smaller w b
    exact ⟨v,a,fun k m => h k (q k m)⟩
  · rintro ⟨w,c,h⟩
    exact ⟨w,c.1,h⟩

theorem dual (B : W → Prop) (f : W → K → Bool) (ks : List K)
    (all : ∀ k, k ∈ ks) (R : K → Prop) :
    (¬ hazard B (support f) (fun k => ¬ R k)) ↔
    ∀ w, critical B (support f) w → ∃ k, support f w k ∧ R k := by
  rw [finiteFrontier B f ks all]
  constructor
  · intro h w c
    exact Classical.byContradiction fun n => h ⟨w,c,fun k s p => n ⟨k,s,p⟩⟩
  · rintro h ⟨w,c,t⟩
    obtain ⟨k,a,b⟩ := h w c
    exact t k a b

def possible (F : W → Prop) (s : W → K → Prop) (q : W → Y) (D : K → Prop) (y : Y) :=
  ∃ w, F w ∧ sub (s w) D ∧ q w = y
def outside (F : W → Prop) (s : W → K → Prop) (q : W → Y) (w : W) :=
  F w ∧ ¬ possible F s q (fun _ => False) (q w)

theorem exposed (F : W → Prop) (s : W → K → Prop) (q : W → Y) (D : K → Prop) :
    hazard (outside F s q) s D ↔
    ∃ y, possible F s q D y ∧ ¬ possible F s q (fun _ => False) y := by
  constructor
  · rintro ⟨w,⟨a,b⟩,t⟩
    exact ⟨q w,⟨w,a,t,rfl⟩,b⟩
  · rintro ⟨_,⟨w,a,t,rfl⟩,b⟩
    exact ⟨w,⟨a,b⟩,t⟩

theorem eraseSafe (F : W → Prop) (s : W → K → Prop) (q : W → Y) (D : K → Prop) :
    (∀ y, possible F s q D y ↔ possible F s q (fun _ => False) y) ↔
    ¬hazard (outside F s q) s D := by
  rw [exposed]
  constructor
  · rintro h ⟨y,p,n⟩
    exact n ((h y).mp p)
  · intro h y
    refine ⟨fun p => Classical.byContradiction (fun n => h ⟨y,p,n⟩),?_⟩
    rintro ⟨w,a,t,e⟩
    exact ⟨w,a,fun k m => (t k m).elim,e⟩

theorem coarser {Z : Type} (F : W → Prop) (s : W → K → Prop) (q : W → Y)
    (g : Y → Z) (D : K → Prop) :
    hazard (outside F s (g ∘ q)) s D → hazard (outside F s q) s D := by
  rintro ⟨w,⟨p,h⟩,t⟩
  refine ⟨w,⟨p,?_⟩,t⟩
  rintro ⟨v,a,b,e⟩
  exact h ⟨v,a,b,congrArg g e⟩
end Frontier27

#print axioms Frontier27.weak
#print axioms Frontier27.strict
#print axioms Frontier27.descend
#print axioms Frontier27.finiteFrontier
#print axioms Frontier27.dual
#print axioms Frontier27.exposed
#print axioms Frontier27.eraseSafe
#print axioms Frontier27.coarser

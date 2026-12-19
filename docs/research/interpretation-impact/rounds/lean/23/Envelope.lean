namespace Envelope23
variable {X P : Type}

def reach (fires : P → X → Prop) (s : P → Prop) (x : X) :=
  ∃ p, s p ∧ fires p x

def fit (fires : P → X → Prop) (pool : P → Prop) (pos neg : X → Prop) (s : P → Prop) :=
  (∀ p, s p → pool p) ∧ (∀ x, pos x → reach fires s x) ∧
  ∀ x, neg x → ¬ reach fires s x

def possible (fires : P → X → Prop) (pool : P → Prop) (neg : X → Prop) :=
  fun p => pool p ∧ ∀ x, neg x → ¬ fires p x

theorem upper (fires : P → X → Prop) (pool : P → Prop) (pos neg : X → Prop)
    (s : P → Prop) (h : fit fires pool pos neg s) :
    ∀ p, s p → possible fires pool neg p :=
  fun p a => ⟨h.1 p a,fun x n hx => h.2.2 x n ⟨p,a,hx⟩⟩

theorem largest (fires : P → X → Prop) (pool : P → Prop) (pos neg : X → Prop) :
    (∃ s, fit fires pool pos neg s) ↔
      fit fires pool pos neg (possible fires pool neg) := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨fun p v => v.1,?_,?_⟩
    · intro x a
      obtain ⟨p,f,e⟩ := h.2.1 x a
      exact ⟨p,upper fires pool pos neg s h p f,e⟩
    · rintro x n ⟨p,a,e⟩
      exact a.2 x n e
  · exact fun h => ⟨_,h⟩

theorem exactMay (fires : P → X → Prop) (pool : P → Prop) (pos neg : X → Prop)
    (live : ∃ s, fit fires pool pos neg s) (x : X) :
    (∃ s, fit fires pool pos neg s ∧ reach fires s x) ↔
      reach fires (possible fires pool neg) x := by
  constructor
  · rintro ⟨s,h,p,a,e⟩
    exact ⟨p,upper _ _ _ _ s h p a,e⟩
  · exact fun u => ⟨_,(largest _ _ _ _).mp live,u⟩

theorem exactMust (fires : P → X → Prop) (pool : P → Prop) (pos neg : X → Prop)
    (x : X) :
    (∀ s, fit fires pool pos neg s → reach fires s x) ↔
      ¬ fit fires pool pos (fun y => neg y ∨ y = x)
        (possible fires pool (fun y => neg y ∨ y = x)) := by
  rw [← largest]
  constructor
  · rintro h ⟨s,a,b,c⟩
    exact c x (.inr rfl) (h s ⟨a,b,fun y n => c y (.inl n)⟩)
  · rintro h s ⟨a,b,c⟩
    apply Classical.byContradiction
    intro n
    exact h ⟨s,a,b,fun y z => z.elim (c y) (fun e => e.symm ▸ n)⟩

theorem refine (fires : P → X → Prop) (pool : P → Prop) (n m : X → Prop)
    (h : ∀ x, n x → m x) :
    ∀ p, possible fires pool m p → possible fires pool n p :=
  fun _ a => ⟨a.1,fun x b => a.2 x (h x b)⟩

-- A claimed negative that is actually possible may delete the truth.
theorem wrongNegative (fires : P → X → Prop) (pool : P → Prop) (neg : X → Prop)
    (gold : P → Prop) (x : X) (n : neg x) (yes : reach fires gold x) :
    ∃ p, gold p ∧ ¬ possible fires pool neg p := by
  obtain ⟨p,h,e⟩ := yes
  exact ⟨p,h,fun k => k.2 x n e⟩

-- Abstract union is sound for an arbitrary compatible family, even when it is not itself feasible.
theorem unionBound (fires : P → X → Prop) (allowed : (P → Prop) → Prop) (x : X) :
    (∃ s, allowed s ∧ reach fires s x) ↔
    reach fires (fun p => ∃ s, allowed s ∧ s p) x := by
  constructor
  · rintro ⟨s,e,p,k,w⟩
    exact ⟨p,⟨s,e,k⟩,w⟩
  · rintro ⟨p,⟨s,e,k⟩,w⟩
    exact ⟨s,e,p,k,w⟩

theorem notJoint :
    let fits := fun s : Bool → Prop => ∃ b, ∀ x, s x ↔ x = b
    (∀ x, ∃ s, fits s ∧ s x) ∧ ¬ ∃ s, fits s ∧ s true ∧ s false := by
  intro fits
  refine ⟨fun x => ⟨fun y => y = x,⟨x,fun _ => Iff.rfl⟩,rfl⟩,?_⟩
  rintro ⟨s,⟨b,h⟩,u,v⟩
  exact Bool.noConfusion (((h true).mp u).trans ((h false).mp v).symm)
end Envelope23

#print axioms Envelope23.upper
#print axioms Envelope23.largest
#print axioms Envelope23.exactMay
#print axioms Envelope23.exactMust
#print axioms Envelope23.refine
#print axioms Envelope23.wrongNegative
#print axioms Envelope23.unionBound
#print axioms Envelope23.notJoint

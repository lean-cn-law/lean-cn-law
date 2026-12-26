namespace Capacity38
open Upper38
variable {X Y G W Q : Type}

/-- Every uncovered point is a free coordinate when the only constraints
are positive triggers and narrow exceptions. A single predicate assigns them jointly. -/
def gap (p n : X → Prop) (x : X) := ¬p x ∧ ¬n x
def extend (p n : X → Prop) (bit : {x // gap p n x} → Prop) (x : X) :=
  p x ∨ ∃ h : gap p n x, bit ⟨x,h⟩
def restrictGap (p n : X → Prop) (v : X → Prop) (x : {x // gap p n x}) := v x.val

theorem consistent (p n : X → Prop) :
    (∃ v, legal p n v) ↔ ∀ x, p x → ¬n x := by
  constructor
  · rintro ⟨_,yes,no⟩ x y z
    exact no x z (yes x y)
  · exact fun ok => ⟨_,(twoExtremes p n ok).1⟩

theorem assign (p n : X → Prop) (ok : ∀ x, p x → ¬n x)
    (b : {x // gap p n x} → Prop) : legal p n (extend p n b) := by
  refine ⟨fun _ a => .inl a,?_⟩
  rintro x neg (yes | ⟨u,_⟩)
  · exact ok x yes neg
  · exact u.2 neg

theorem readBack (p n : X → Prop) (b : {x // gap p n x} → Prop) :
    restrictGap p n (extend p n b) = b := by
  funext x
  apply propext
  constructor
  · rintro (yes|⟨_,value⟩)
    · exact False.elim (x.property.1 yes)
    · exact value
  · exact fun value => .inr ⟨x.property,value⟩

theorem reconstruct (p n v : X → Prop) (ok : legal p n v) :
    extend p n (restrictGap p n v) = v := by
  classical
  funext x
  apply propext
  constructor
  · rintro (yes|⟨_,value⟩)
    · exact ok.1 _ yes
    · exact value
  · intro value
    by_cases h : p x
    · exact .inl h
    · exact .inr ⟨⟨h,fun deny => ok.2 x deny value⟩,value⟩

/-- A raw report may have multiple fact completions and multiple readings.
Only a JOINT completion can support the answer. -/
def envelope (completion : W → X → Prop) (scope : X → Prop)
    (a : Q → X → Prop) (fault : (Q → Prop) → Prop)
    (emit : X → G → Prop) (w : W) (g : G) :=
  ∃ x, completion w x ∧ bound scope a fault x ∧ emit x g

theorem universalExclusion (completion : W → X → Prop) (scope : X → Prop)
    (a : Q → X → Prop) (fault : (Q → Prop) → Prop)
    (emit : X → G → Prop) (w : W) (g : G) :
    ¬envelope completion scope a fault emit w g ↔
      ∀ x, completion w x → scope x → emit x g →
      ∀ b, fault b → ∃ q, ¬b q ∧ ¬a q x := by
  constructor
  · intro no x has hs val
    exact (reject scope a fault x hs).mp (fun z => no ⟨x,has,z,val⟩)
  · rintro test ⟨x,has,ok,val⟩
    exact (reject scope a fault x ok.1).mpr (test x has ok.1 val) ok

/-- Sufficient direct simulation without assuming that each real reading has
a pre-existing registered model identifier. -/
theorem external (real : W → Y → Prop) (r : Y → G → Prop)
    (completion : W → X → Prop) (scope : X → Prop)
    (a : Q → X → Prop) (fault : (Q → Prop) → Prop)
    (emit : X → G → Prop)
    (bridge : ∀ w y, real w y → ∃ x, completion w x ∧ scope x ∧
      (∃ b, fault b ∧ ∀ q, ¬b q → a q x) ∧ (∀ g, r y g → emit x g)) :
    ∀ w g, (∃ y, real w y ∧ r y g) → envelope completion scope a fault emit w g := by
  rintro w g ⟨y,h,v⟩
  obtain ⟨x,comp,hs,obs,sim⟩ := bridge w y h
  exact ⟨x,comp,⟨hs,obs⟩,sim _ v⟩

/-- If an explicit residual path cannot be restricted, every value remains possible. -/
theorem unrestricted (completion : W → X → Prop) (scope : X → Prop)
    (a : Q → X → Prop) (fault : (Q → Prop) → Prop)
    (emit : X → G → Prop) (w : W) (other : X) (compatible : completion w other)
    (included : bound scope a fault other) (unknown : ∀ g, emit other g) :
    ∀ g, envelope completion scope a fault emit w g :=
  fun g => ⟨other,compatible,included,unknown g⟩
end Capacity38

#print axioms Capacity38.consistent
#print axioms Capacity38.assign
#print axioms Capacity38.readBack
#print axioms Capacity38.reconstruct
#print axioms Capacity38.universalExclusion
#print axioms Capacity38.external
#print axioms Capacity38.unrestricted

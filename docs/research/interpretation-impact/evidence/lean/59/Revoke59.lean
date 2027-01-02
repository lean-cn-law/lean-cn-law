import Binder59
namespace Revoke59
-- Observation denotes exactly the fields on which a later selection is allowed to depend.
variable {W B Y : Type}
def answers (domain : W → Prop) (key : W → B) (target : W → Y) (pick : B → Prop) (y : Y) :=
  ∃ x, domain x ∧ pick (key x) ∧ target x = y
def alignedAnswers (old new : W → Prop) (key : W → B) (target : W → Y) :=
  ∀ x, new x → ∃ z, old z ∧ key z = key x ∧ target z = target x

theorem allSelections (old new : W → Prop) (key : W → B) (target : W → Y) :
    (∀ pick y, answers new key target pick y → answers old key target pick y) ↔
      alignedAnswers old new key target := by
  constructor
  · intro h x hx
    exact h (fun k => k = key x) (target x) ⟨x,hx,rfl,rfl⟩
  · rintro h pick y ⟨x,hx,p,e⟩
    obtain ⟨z,hz,t,s⟩ := h x hx
    exact ⟨z,hz,t.symm ▸ p,s.trans e⟩

theorem afterWithdrawal (old new : W → Prop) (key : W → B) (target : W → Y)
    (sub : ∀ x, old x → new x) :
    (∀ pick, answers old key target pick = answers new key target pick) ↔
      alignedAnswers old new key target := by
  rw [← allSelections]
  constructor
  · intro e pick y ok
    rw [e]
    exact ok
  · intro h pick
    funext y
    apply propext
    refine ⟨?_,h pick y⟩
    rintro ⟨x,hx,p,e⟩
    exact ⟨x,sub _ hx,p,e⟩

theorem coarse {C : Type} (old new : W → Prop) (key : W → B) (target : W → Y)
    (h : alignedAnswers old new key target) (f : B → C) : alignedAnswers old new (f ∘ key) target := by
  intro x hx
  obtain ⟨z,hz,p,q⟩ := h x hx
  exact ⟨z,hz,congrArg f p,q⟩

-- A released equality constraint lets the two witnesses choose different labels.
def pair {I : Type} (same : Bool) (a b : I → Prop) :=
  ∃ i j, a i ∧ b j ∧ (same = true → i = j)
theorem mismatch {I : Type} (a b : I → Prop) :
    pair false a b ∧ ¬pair true a b ↔
    (∃ i, a i) ∧ (∃ j, b j) ∧ ∀ k, a k → ¬ b k := by
  constructor
  · rintro ⟨⟨i,j,x,y,_⟩,no⟩
    exact ⟨⟨i,x⟩,⟨j,y⟩,fun k p q => no ⟨k,k,p,q,fun _ => rfl⟩⟩
  · rintro ⟨⟨i,x⟩,⟨j,y⟩,no⟩
    refine ⟨⟨i,j,x,y,by simp⟩,?_⟩
    rintro ⟨p,q,u,v,e⟩
    exact no p u ((e rfl).symm ▸ v)

def opposed (a b : Bool → Prop) :=
  (a false ∧ ¬a true ∧ b true ∧ ¬b false) ∨
  (a true ∧ ¬a false ∧ b false ∧ ¬b true)
theorem twoLabels (a b : Bool → Prop) : pair false a b ∧ ¬pair true a b ↔ opposed a b := by
  rw [mismatch]
  constructor
  · rintro ⟨⟨i,x⟩,⟨j,y⟩,no⟩
    cases i <;> cases j
    · exact (no _ x y).elim
    · exact .inl ⟨x,fun h => no _ h y,y,no _ x⟩
    · exact .inr ⟨x,fun h => no _ h y,y,no _ x⟩
    · exact (no _ x y).elim
  · rintro (⟨x,n,y,m⟩|⟨x,n,y,m⟩)
    · refine ⟨⟨_,x⟩,⟨_,y⟩,?_⟩
      intro k a' b'
      cases k
      · exact m b'
      · exact n a'
    · refine ⟨⟨_,x⟩,⟨_,y⟩,?_⟩
      intro k a' b'
      cases k
      · exact n a'
      · exact m b'

open Binder59 Binder59.K
abbrev Evidence := K → Bool → Prop
def fits (e : Evidence) (r : Row) := ∀ i, e i (r i)
def visible (e : Evidence) (s : Bool) (x y : Bool) :=
  ∃ r, fits e r ∧ valid s r ∧ out r = (x,y)
def left (e : Evidence) (x k : Bool) :=
  ∃ u a b, e source u ∧ e excA a ∧ e excB b ∧ e tagL k ∧ Except59.applies (u && k) a b = x
def right (e : Evidence) (y k : Bool) :=
  ∃ p r, e actor p ∧ e purpose r ∧ e tagR k ∧ (k && p && r) = y
def bind (u l a b p k r : Bool) : Row
  | source => u
  | tagL => l
  | excA => a
  | excB => b
  | actor => p
  | tagR => k
  | purpose => r

theorem split (e : Evidence) (s x y : Bool) :
    visible e s x y ↔ pair s (left e x) (right e y) := by
  constructor
  · rintro ⟨z,h,g,q⟩
    exact ⟨z tagL,z tagR,⟨z source,z excA,z excB,h _,h _,h _,h _,congrArg Prod.fst q⟩,
      ⟨z actor,z purpose,h _,h _,h _,congrArg Prod.snd q⟩,g⟩
  · rintro ⟨l,k,⟨u,a,b,hu,ha,hb,hl,rfl⟩,⟨p,r,hp,hr,hk,rfl⟩,q⟩
    refine ⟨bind u l a b p k r,?_,q,rfl⟩
    intro i
    cases i
    · exact hu
    · exact hl
    · exact ha
    · exact hb
    · exact hp
    · exact hk
    · exact hr

theorem newAnswer (e : Evidence) (x y : Bool) :
    visible e false x y ∧ ¬visible e true x y ↔ opposed (left e x) (right e y) := by
  rw [split,split,twoLabels]

theorem files (e : Evidence) (s x y : Bool) :
    visible e s x y ↔ ∃ f : Docket59.FileFacts Bool,
     fits e (observed f false (!s)) ∧ (Docket59.flags f false).1 = x ∧
       (Docket59.flags f (!s)).2 = y := by
  constructor
  · rintro ⟨z,h,g,q⟩
    have d := faithful (realize z) false (!s)
    rw [reachable z s g,q] at d
    exact ⟨realize z,by rwa [reachable z s g],congrArg Prod.fst d.symm,congrArg Prod.snd d.symm⟩
  · rintro ⟨f,h,u,v⟩
    exact ⟨_,h,aligned f _ _ s (by intro eq; simp [eq]),by rw [faithful,u,v]⟩

-- Six other bits are fixed. Dropping the equality can change an answer exactly
-- when the actor and purpose gates are both on, independent of the left branch.
theorem fixedGate (z : Row) :
    (∃ a b : Row, (∀ i ∈ choose true, a i = z i ∧ b i = z i) ∧ out a ≠ out b) ↔
    z actor = true ∧ z purpose = true := by
  constructor
  · rintro ⟨a,b,c,h⟩
    have same := fun i m => (c i m).1.trans (c i m).2.symm
    have u := same source (by decide)
    have l := same tagL (by decide)
    have ha := same excA (by decide)
    have hb := same excB (by decide)
    obtain ⟨pa,pb⟩ := c actor (by decide)
    obtain ⟨ra,rb⟩ := c purpose (by decide)
    apply Classical.byContradiction
    intro bad
    apply h
    unfold out
    rw [u,l,ha,hb,pa,pb,ra,rb]
    by_cases q : z actor = true
    · simp [q,show z purpose = false from Bool.eq_false_iff.mpr (fun x => bad ⟨q,x⟩)]
    · simp [show z actor = false from Bool.eq_false_iff.mpr q]
  · rintro ⟨p,r⟩
    refine ⟨bind (z source) (z tagL) (z excA) (z excB) (z actor) false (z purpose),
      bind (z source) (z tagL) (z excA) (z excB) (z actor) true (z purpose),?_,?_⟩
    · intro i m
      cases i <;> simp [choose,bind] at m ⊢
    · simp [out,bind,p,r]
end Revoke59
#print axioms Revoke59.allSelections
#print axioms Revoke59.afterWithdrawal
#print axioms Revoke59.coarse
#print axioms Revoke59.mismatch
#print axioms Revoke59.twoLabels
#print axioms Revoke59.split
#print axioms Revoke59.newAnswer
#print axioms Revoke59.files
#print axioms Revoke59.fixedGate

-- A selection may use only the evidence actually visible at decision time.
namespace Visible
open Robust Ground Complete
variable {F I O P : Type} {n : Nat}

def supports (d : Problem F I n) (f : F) (i : I) : Prop :=
  i ∈ d.readings f ∧ ∀ s, extension (d.net f i) (den s) → d.win f i s = true

def based (d : Problem F I n) (view : F → O) : Prop :=
  valid d ∧ ∃ pick : O → I, ∀ f ∈ d.facts, supports d f (pick (view f))

def groups (d : Problem F I n) (view : F → O) : Prop :=
  valid d ∧ ∀ o, (∃ f ∈ d.facts, view f = o) →
    ∃ i, ∀ f ∈ d.facts, view f = o → supports d f i

theorem basedIff (d : Problem F I n) (view : F → O) :
    based d view ↔ groups d view := by
  constructor
  · rintro ⟨ok,pick,h⟩
    refine ⟨ok,fun o _ => ⟨pick o,?_⟩⟩
    rintro f hf rfl
    exact h f hf
  · rintro ⟨ok,h⟩
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ok.1
    obtain ⟨fallback,_⟩ := List.exists_mem_of_ne_nil _ (ok.2 x hx)
    have can : ∀ o, ∃ i, ∀ f ∈ d.facts, view f = o → supports d f i := by
      intro o
      by_cases existsHere : ∃ f ∈ d.facts, view f = o
      · exact h o existsHere
      · exact ⟨fallback,fun f hf eq => False.elim (existsHere ⟨f,hf,eq⟩)⟩
    exact ⟨ok,fun o => Classical.choose (can o),
      fun f hf => Classical.choose_spec (can (view f)) f hf rfl⟩

theorem refinement (d : Problem F I n) (prior : F → O) (finer : F → P)
    (refines : ∀ x ∈ d.facts, ∀ y ∈ d.facts, finer x = finer y → prior x = prior y)
    (yes : based d prior) : based d finer := by
  rw [basedIff]
  obtain ⟨ok,pick,h⟩ := yes
  refine ⟨ok,?_⟩
  rintro o ⟨x,hx,rfl⟩
  refine ⟨pick (prior x),?_⟩
  intro y hy eq
  rw [← refines y hy x hx eq]
  exact h y hy

theorem fullInformation (d : Problem F I n) :
    based d id ↔ check d .every .some .every = some true := by
  rw [checkExact,basedIff]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,?_⟩
    intro f hf
    obtain ⟨i,hi⟩ := h f ⟨f,hf,rfl⟩
    exact ⟨i,hi f hf rfl⟩
  · rintro ⟨ok,h⟩
    refine ⟨ok,?_⟩
    rintro o ⟨f,hf,rfl⟩
    obtain ⟨i,hi⟩ := h f hf
    refine ⟨i,?_⟩
    intro y _ eq
    change y = f at eq
    subst y
    exact hi

theorem noneVisible (d : Problem F I n) :
    based d (fun _ => ()) ↔ uniform d := by
  constructor
  · rintro ⟨ok,p,h⟩
    exact ⟨ok,p (),h⟩
  · rintro ⟨ok,i,h⟩
    exact ⟨ok,fun _ => i,h⟩

theorem twoFacts (d : Problem F I n) (x y : F) (fs : d.facts = [x,y])
    (yes : check d .every .some .every = some true) (nu : ¬uniform d)
    (view : F → O) : based d view ↔ view x ≠ view y := by
  classical
  constructor
  · rintro ⟨ok,pick,h⟩ eq
    apply nu
    refine ⟨ok,pick (view x),?_⟩
    intro f hf
    have e : view f = view x := by
      rw [fs] at hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl
      · rfl
      · exact eq.symm
    rw [← e]
    exact h f hf
  · intro neq
    apply refinement d id view _ ((fullInformation d).mpr yes)
    intro a ha b hb
    rw [fs] at ha hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [Ne.symm neq]

open Property
theorem propertyView (view : Fact → O) :
    based (problem [day90,seam]) view ↔ view day90 ≠ view seam :=
  twoFacts _ _ _ rfl localButNotUniform.1 localButNotUniform.2 view

-- Pairwise test within each class of indistinguishable records.
theorem binaryIntersection (good : F → Bool → Prop) :
    (∃ b, ∀ f, good f b) ↔ ∀ x y, ∃ b, good x b ∧ good y b := by
  constructor
  · rintro ⟨b,h⟩ x y
    exact ⟨b,h x,h y⟩
  · intro pairs
    by_cases h : ∀ f, good f false
    · exact ⟨false,h⟩
    obtain ⟨x,hx⟩ := Classical.not_forall.mp h
    refine ⟨true,?_⟩
    intro y
    obtain ⟨b,hb,hy⟩ := pairs x y
    cases b
    · exact False.elim (hx hb)
    · exact hy

theorem threeLabels :
    (∀ x y : Fin 3, ∃ b : Fin 3, b ≠ x ∧ b ≠ y) ∧
    ¬ (∃ b : Fin 3, ∀ x : Fin 3, b ≠ x) := by decide
theorem binaryBased (d : Problem F Bool n) (view : F → O) :
    based d view ↔ valid d ∧ ∀ x ∈ d.facts, ∀ y ∈ d.facts, view x = view y →
      ∃ b, supports d x b ∧ supports d y b := by
  constructor
  · rintro ⟨ok,pick,h⟩
    refine ⟨ok,?_⟩
    intro x hx y hy eq
    exact ⟨pick (view x),h x hx,by rw [eq]; exact h y hy⟩
  · rintro ⟨ok,h⟩
    rw [basedIff]
    refine ⟨ok,?_⟩
    intro o _
    let Cell := {f // f ∈ d.facts ∧ view f = o}
    have pair : ∀ x y : Cell, ∃ b, supports d x.val b ∧ supports d y.val b :=
      fun x y => h x.val x.property.1 y.val y.property.1
        (x.property.2.trans y.property.2.symm)
    obtain ⟨b,hb⟩ := (binaryIntersection (fun x : Cell => supports d x.val)).mpr pair
    exact ⟨b,fun f hf he => hb ⟨f,hf,he⟩⟩

def viewKey (k : Nat) (f : Fact) : List Nat :=
  [if k.testBit 0 then f.timing.ctorIdx else 0,
   if k.testBit 1 then f.term.ctorIdx else 0,
   if k.testBit 2 && f.written then 1 else 0,
   if k.testBit 3 && f.recipient then 1 else 0]

theorem visibleFields (k : Fin 16) :
    based (problem [day90,seam]) (viewKey k.val) ↔
      (k.val.testBit 0 || k.val.testBit 1) = true := by
  rw [propertyView]
  revert k
  decide
end Visible

#print axioms Visible.basedIff
#print axioms Visible.refinement
#print axioms Visible.fullInformation
#print axioms Visible.noneVisible
#print axioms Visible.twoFacts
#print axioms Visible.propertyView
#print axioms Visible.binaryIntersection
#print axioms Visible.threeLabels
#print axioms Visible.binaryBased
#print axioms Visible.visibleFields

#eval IO.println (String.join ((List.range 16).map fun k =>
  if Visible.viewKey k Property.day90 == Visible.viewKey k Property.seam then "0" else "1"))

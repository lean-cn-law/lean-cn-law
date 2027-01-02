namespace Alias25
open CnLaw.Interpretation Rules25 Class25 Transfer25 Fix25 Generated25
variable {X O K : Type}

theorem extensional (D u v : X → Prop) :
    EquivalentOn D u v ↔ Trace24.agrees D u v :=
  ⟨fun h x i => propext (h x i),fun h x i => Iff.of_eq (h x i)⟩

theorem finiteSeparation (D u : X → Prop) (old : List (X → Prop))
    (different : ∀ v ∈ old, ¬ EquivalentOn D u v) :
    ∃ s : List X, s.length ≤ old.length ∧ (∀ t ∈ s, D t) ∧
      ∀ v ∈ old, ¬ EquivalentOn (Trace24.panel s) u v := by
  obtain ⟨s,a,b,c⟩ := Trace24.missing D u old (fun ⟨v,i,h⟩ => different v i ((extensional _ _ _).mpr h))
  exact ⟨s,a,b,fun v i h => c ⟨v,i,(extensional _ _ _).mp h⟩⟩

variable [DecidableEq K]
theorem lowerCarry (c : Code K) (l : live (spec c)) (a : O) (lo real : O → K → Prop)
    (sound : ∀ x, lo a x → real a x) (w : ∃ x, lo a x ∧ status c x = 1) :
    ∀ s, fits (spec c) s → family real a s := by
  obtain ⟨x,i,r⟩ := w
  exact (uniform _ l _ _).mpr ⟨x,sound x i,(accepts _ _ l).mp r⟩

theorem upperDrop (c : Code K) (l : live (spec c)) (a : O) (real hi : O → K → Prop)
    (anchored : ∃ x, real a x) (cover : ∀ x, real a x → hi a x)
    (all : ∀ x, hi a x → status c x = 2) :
    (∃ x, real a x) ∧ ∀ s, fits (spec c) s → ¬ family real a s :=
  ⟨anchored,(allGone _ _ _).mpr (fun x i => (refuses _ _ l).mp (all x (cover x i)))⟩

theorem upperNovel (c : Code K) (l : live (spec c)) (old : O → Prop) (x : K)
    (real hi : O → K → Prop) (cover : ∀ a, old a → real a x → hi a x)
    (apart : ∀ a, old a → ¬ hi a x) (g : status c x = 3) : introduced (spec c) old real x :=
  (add c l old real x).mpr ⟨fun a i h => apart a i (cover a i h),g⟩

def narrow (_ : Unit) (x : Nat) := x = 0
def wider (_ : Unit) (x : Nat) := x = 0 ∨ x = 1
theorem missedAlias :
    (∃ x, narrow () x) ∧ (∀ x, narrow () x → status fP x = 2) ∧
    (∀ s, fits (spec fP) s → family wider () s) ∧ live (spec fP) := by
  have l := (ok fP).mp (by decide)
  refine ⟨⟨0,rfl⟩,?_,?_,l⟩
  · intro x h
    change x = 0 at h
    subst x
    decide
  · exact (uniform _ l _ _).mpr ⟨1,Or.inr rfl,(accepts _ _ l).mp (by decide)⟩

-- Conditional same-role comparison on a hypothetical two-slot predecessor inventory.
def inventory (x : Nat) := x = 0 ∨ x = 1
theorem concurrent :
    live (spec fP) ∧
    (inventory 1 ∧ ∀ s, fits (spec fP) s → family Eq 1 s) ∧
    (inventory 0 ∧ ∀ s, fits (spec fP) s → ¬ family Eq 0 s) ∧
    introduced (spec fP) inventory Eq 3 := by
  have l := (ok fP).mp (by decide)
  refine ⟨l,(carry fP l inventory Eq 1).mpr ⟨Or.inr rfl,1,rfl,by decide⟩,
    (retire fP l inventory Eq 0 ⟨0,rfl⟩).mpr ⟨Or.inl rfl,⟨0,rfl⟩,?_⟩,
    (add fP l inventory Eq 3).mpr ⟨?_,by decide⟩⟩
  · intro x i
    subst x
    decide
  · intro x i
    unfold inventory at i
    omega

theorem notNewUnderRename :
    ¬ introduced (spec fP) inventory (fun a x => a = x ∨ (a = 1 ∧ x = 3)) 3 :=
  fun h => h.1 ⟨1,Or.inr rfl,Or.inr ⟨rfl,rfl⟩⟩
end Alias25

#print axioms Alias25.extensional
#print axioms Alias25.finiteSeparation
#print axioms Alias25.lowerCarry
#print axioms Alias25.upperDrop
#print axioms Alias25.upperNovel
#print axioms Alias25.missedAlias
#print axioms Alias25.concurrent
#print axioms Alias25.notNewUnderRename

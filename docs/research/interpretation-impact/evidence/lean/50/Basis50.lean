import Prior48
namespace Basis50
variable {P F I : Type} (ok : P → Prop) (uses : P → F → Prop) (legal : P → Prop)
def generate (allow : F → Prop) (p : P) := ok p ∧ ∀ f, uses p f → allow f
def required (f : F) := ∃ p, legal p ∧ uses p f
def envelope (p : P) := generate ok uses (required uses legal) p
def contamination (p : P) := envelope ok uses legal p ∧ ¬legal p

theorem license (faith : ∀ p, legal p → ok p) (d : F → Prop) :
    (∀ p, legal p → generate ok uses d p) ↔ ∀ f, required uses legal f → d f := by
  constructor
  · rintro h f ⟨p,hp,u⟩
    exact (h p hp).2 f u
  · exact fun h p hp => ⟨faith p hp,fun f u => h f ⟨p,hp,u⟩⟩

theorem closure (faith : ∀ p, legal p → ok p) :
    ∀ p, legal p → envelope ok uses legal p :=
  (license ok uses legal faith _).mpr (fun _ h => h)

theorem least (d : F → Prop) (cover : ∀ p, legal p → generate ok uses d p) :
    ∀ p, envelope ok uses legal p → generate ok uses d p := by
  intro p h
  refine ⟨h.1,?_⟩
  intro f z
  obtain ⟨q,m,u⟩ := h.2 f z
  exact (cover q m).2 f u

theorem representable :
    (∃ d, generate ok uses d = legal) ↔
      (∀ p, legal p → ok p) ∧ ¬∃ p, contamination ok uses legal p := by
  constructor
  · rintro ⟨d,e⟩
    have h : ∀ p, legal p → generate ok uses d p := by rw [e];exact fun _ => id
    refine ⟨fun p v => (h p v).1,?_⟩
    rintro ⟨p,pin,no⟩
    exact no (e ▸ least ok uses legal d h p pin)
  · rintro ⟨f,no⟩
    refine ⟨required uses legal,funext fun p => propext ⟨?_,closure ok uses legal f p⟩⟩
    exact fun e => Classical.byContradiction fun c => no ⟨p,e,c⟩

def family (d : I → F → Prop) (p : P) := ∃ i, generate ok uses (d i) p
def soundBlocks (block : I → P → Prop) :=
  (∀ p, legal p → ∃ i, block i p) ∧
  ∀ i p, envelope ok uses (block i) p → legal p

/-- An exact family of I dictionaries exists iff legal parses can be covered
by I sets whose separate feature recombinations introduce no illegal parse. -/
theorem splitExact (faith : ∀ p, legal p → ok p) :
    (∃ d : I → F → Prop, family ok uses d = legal) ↔
    ∃ b : I → P → Prop, soundBlocks ok uses legal b := by
  constructor
  · rintro ⟨d,e⟩
    refine ⟨fun i => generate ok uses (d i),?_,?_⟩
    · intro p h
      rw [← e] at h
      exact h
    · intro i p h
      rw [← e]
      exact ⟨i,least ok uses _ (d i) (fun _ => id) p h⟩
  · rintro ⟨b,h,g⟩
    refine ⟨fun i => required uses (b i),funext fun p => propext ⟨?_,?_⟩⟩
    · rintro ⟨i,v⟩
      exact g i p v
    · intro v
      obtain ⟨i,bi⟩ := h p v
      exact ⟨i,faith p v,fun f u => ⟨p,bi,u⟩⟩

/-- Every distinct pair in the witness family forces a false reading if
placed in the same profile. This bounds the number of profiles below. -/
theorem packing {T : Type} (sample : T → P) (inSet : ∀ x, legal (sample x))
    (cross : ∀ a b, a ≠ b → ∃ p, ok p ∧ ¬legal p ∧
       ∀ f, uses p f → uses (sample a) f ∨ uses (sample b) f)
    (d : I → F → Prop) (exactD : family ok uses d = legal) :
    ∃ j : T → I, ∀ a b, j a = j b → a = b := by
  have takeOne : ∀ x, ∃ i, generate ok uses (d i) (sample x) := by
    intro x
    change family ok uses d (sample x)
    rw [exactD]
    exact inSet x
  let j := fun x => Classical.choose (takeOne x)
  have pick : ∀ x, generate ok uses (d (j x)) (sample x) :=
    fun x => Classical.choose_spec (takeOne x)
  refine ⟨j,?_⟩
  intro a b eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨p,op,np,u⟩ := cross a b ne
  apply np
  rw [← exactD]
  refine ⟨j a,op,?_⟩
  intro f m
  rcases u f m with t|t
  · exact (pick a).2 f t
  · rw [eq]
    exact (pick b).2 f t

/-- A single labelled local parse component can be shared by all profiles
only if it occurs somewhere, unless the dictionary is redundant. -/
theorem minimalProfile (faith : ∀ p, legal p → ok p)
    (possible : ∃ d, generate ok uses d = legal) :
    generate ok uses (required uses legal) = legal ∧
      ∀ d, generate ok uses d = legal → ∀ f, required uses legal f → d f := by
  have no := ((representable ok uses legal).mp possible).2
  constructor
  · exact funext fun p => propext
      ⟨fun v => Classical.byContradiction (fun h => no ⟨p,v,h⟩),closure ok uses legal faith p⟩
  · intro d e
    apply (license ok uses legal faith d).mp
    rw [e]
    exact fun _ => id
end Basis50

#print axioms Basis50.license
#print axioms Basis50.closure
#print axioms Basis50.least
#print axioms Basis50.representable
#print axioms Basis50.splitExact
#print axioms Basis50.packing
#print axioms Basis50.minimalProfile

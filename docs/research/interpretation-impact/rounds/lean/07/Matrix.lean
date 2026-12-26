namespace Matrix
open Meeting
abbrev Id6 := Fin 6
abbrev Row := Fin 3

def compact (x : Row) : RecallCase :=
  match x.val with
  | 0 => compactWitnessA
  | 1 => compactWitnessB
  | _ => compactWitnessC

def value (c : RecallCase) (i : Id6) : FactStatus :=
  (outputs c)[i.val]?.getD .undetermined

def bit (c : RecallCase) (i : Id6) := decide (value c i = .established)

def code (i : Id6) : Nat := match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | 4 => 5
  | _ => 3
def test (i : Id6) (x : Row) := (code i).testBit x.val

theorem lengths (c : RecallCase) : (outputs c).length = 6 := rfl
theorem exactTable : ∀ i x,
    value (compact x) i = FactStatus.ofBool (test i x) := by decide
theorem projects (i : Id6) (x : Row) : bit (compact x) i = test i x := by
  unfold bit
  rw [exactTable]
  cases test i x <;> decide

theorem different : ∀ i j : Id6, i ≠ j → ∃ x, test i x ≠ test j x := by decide
theorem silent : ∀ omitted : Id6, ∀ x : Row, ∀ b : Bool,
    ∃ i : Id6, i ≠ omitted ∧ test i x = b := by decide
theorem detectPair : ∀ omitted : Id6, ∃ x y : Row, x ≠ y ∧
    ∀ i : Id6, i ≠ omitted → test i x ≠ test omitted x ∨ test i y ≠ test omitted y := by decide
theorem projectedSilent (omitted : Id6) (x : Row) (b : Bool) :
    ∃ i : Id6, i ≠ omitted ∧ bit (compact x) i = b := by
  simp only [projects]
  exact silent omitted x b

theorem extremePairs : ∀ b : Bool, ∀ x y : Row, ∃ i : Id6, test i x = b ∧ test i y = b := by decide
theorem extremeTriples : ∀ b : Bool, ¬ ∃ i : Id6, ∀ x, test i x = b := by decide

-- A controlled mutation tightens the charter path by an extra condition.
def mutant (c : RecallCase) : FactStatus :=
  FactStatus.and (value c 1) c.orderedConvenes

theorem sameOnThree : ∀ x : Row, mutant (compact x) = value (compact x) 1 := by decide
theorem heldSeparate : value charterWitness 1 = .established ∧ mutant charterWitness = .negated :=
  by decide

theorem differentFromAll : ∀ i : Id6, ∃ c : RecallCase, mutant c ≠ value c i := by
  intro i
  by_cases eq : i = 1
  · subst i
    exact ⟨charterWitness,by decide⟩
  obtain ⟨x,ne⟩ := different 1 i (Ne.symm eq)
  refine ⟨compact x,?_⟩
  rw [sameOnThree]
  intro bad
  apply ne
  rw [← projects,← projects]
  simp [bit,bad]

def switches (k : Nat) : RecallCase :=
  { charterWitness with
    councilConvenes := .ofBool (k.testBit 0)
    charterConvenes := .ofBool (k.testBit 1)
    supervisoryConvenes := .ofBool (k.testBit 2)
    orderedConvenes := .ofBool (k.testBit 3)
    membersSelfConvene := .ofBool (k.testBit 4)
    selfConvocationQualified := .established
    representativeAssembly := .established
    charterConfersRecall := .established
    representativesConvene := .ofBool (k.testBit 5)
    representativeCount := 60
    representativeYes := 40 }

theorem privateWitness : ∀ i j : Id6,
    value (switches (2^i.val)) j = FactStatus.ofBool (decide (i = j)) := by decide

theorem sixNeeded (xs : List RecallCase)
    (detect : ∀ i : Id6, ∃ c ∈ xs, Audit.uniqueAt (bit c) i) : 6 ≤ xs.length := by
  classical
  have third : ∀ a b : Id6, ∃ z : Id6, z ≠ a ∧ z ≠ b := by decide
  let pick (i : Id6) := Classical.choose (detect i)
  have pickOK (i : Id6) : pick i ∈ xs ∧ Audit.uniqueAt (bit (pick i)) i :=
    Classical.choose_spec (detect i)
  have inj : Function.Injective pick := by
    intro i j eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨z,zi,zj⟩ := third i j
    apply Audit.oneAtMost _ i j z ne zi zj
    exact ⟨(pickOK i).2,by rw [eq]; exact (pickOK j).2⟩
  have sub : (List.finRange 6).map pick ⊆ xs := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact (pickOK i).1
  have nodup : ((List.finRange 6).map pick).Nodup :=
    (List.nodup_finRange 6).map pick (fun _ _ h e => h (inj e))
  simpa using nodup.length_le_of_subset sub

theorem sixSuffice :
    ∀ i : Id6, ∃ c ∈ (List.finRange 6).map (fun j => switches (2^j.val)),
      Audit.uniqueAt (bit c) i := by
  intro i
  refine ⟨switches (2^i.val),List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,?_⟩
  intro j ne
  simp [bit,privateWitness,Ne.symm ne,FactStatus.ofBool]

def unknown : RecallCase := {charterWitness with charterConvenes := .undetermined}
def negative : RecallCase := {charterWitness with charterConvenes := .negated}
theorem falseCollapse :
    value unknown 1 = .undetermined ∧ value negative 1 = .negated ∧
    bit unknown 1 = bit negative 1 := by decide
end Matrix

namespace PropertyChange
open Robust Ground Complete Expansion Property CnLaw.Semantics.PropertyRenewal

def strict (fs : List Fact) := {problem fs with readings := fun _ => [false]}
def more (f : Fact) : List Bool := if f.term == .statutory then [] else [true]

theorem sameDomain (fs : List Fact) : add (strict fs) more = problem fs := by
  have eq : (fun f => [false] ++ more f) = admitted := by
    funext f
    simp only [more,admitted]
    split <;> rfl
  unfold strict add problem
  simp only [eq]

theorem onlyBreaker (fs : List Fact) :
    breaker (strict fs) more false ↔ seam ∈ fs ∨
      ∃ f ∈ fs, f.term ≠ .statutory ∧ refusalNotice (encode f) = .yes := by
  constructor
  · rintro ⟨f,hf,a,ha,s,he,ne⟩
    have allowed : f.term ≠ .statutory ∧ a = true := by
      by_cases h : f.term = .statutory <;> simp [more,h] at ha
      exact ⟨h,ha⟩
    obtain ⟨term,rfl⟩ := allowed
    have pos := (observationExact (encode f) true s he).mp (Bool.ne_false_iff.mp ne)
    by_cases h : f = seam
    · exact .inl (h ▸ hf)
    · have eq := Classical.byContradiction (fun diff => h ((onlySplit f).mp diff))
      exact .inr ⟨f,hf,term,eq.trans pos⟩
  · rintro (hs|⟨f,hf,hp,h⟩)
    · refine ⟨seam,hs,true,by decide,solve _,groundExt _,?_⟩
      exact Bool.ne_false_iff.mpr ((observationExact _ _ _ (groundExt _)).mpr (by decide))
    · refine ⟨f,hf,true,by simp [more,hp],solve _,groundExt _,?_⟩
      exact Bool.ne_false_iff.mpr ((observationExact _ _ _ (groundExt _)).mpr (strictPreserved _ h))

theorem factReplacement :
    check (strict [day90]) .every .every .every = some true ∧
    check (strict [seam]) .some .some .some = some false ∧
    check (strict [day90,seam]) .every .every .every = some false ∧
    check (strict [day90,seam]) .some .some .some = some true := by decide

theorem reuseNo (fs : List Fact) (old : robust (strict fs) false) :
    robust (problem fs) false ↔ seam ∉ fs := by
  rw [← sameDomain, delta _ _ _ old, onlyBreaker]
  constructor
  · intro no hit
    exact no (.inl hit)
  · intro miss
    rintro (hit|⟨f,hf,_,yes⟩)
    · exact miss hit
    · have h := groundExt (net (encode f) false)
      have neg : has (solve _) 0 = false :=
        old.2 f false (solve (net (encode f) false)) ⟨hf,by simp [strict],h⟩
      exact Bool.false_ne_true (neg.symm.trans ((observationExact _ false _ h).mpr yes))
end PropertyChange

#print axioms Matrix.lengths
#print axioms Matrix.exactTable
#print axioms Matrix.projects
#print axioms Matrix.different
#print axioms Matrix.silent
#print axioms Matrix.detectPair
#print axioms Matrix.projectedSilent
#print axioms Matrix.extremePairs
#print axioms Matrix.extremeTriples
#print axioms Matrix.sameOnThree
#print axioms Matrix.heldSeparate
#print axioms Matrix.differentFromAll
#print axioms Matrix.privateWitness
#print axioms Matrix.sixNeeded
#print axioms Matrix.sixSuffice
#print axioms Matrix.falseCollapse
#print axioms PropertyChange.sameDomain
#print axioms PropertyChange.onlyBreaker
#print axioms PropertyChange.factReplacement
#print axioms PropertyChange.reuseNo

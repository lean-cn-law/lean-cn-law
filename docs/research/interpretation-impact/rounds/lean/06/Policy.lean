-- Policy comparison on correlated completions. No assumption of rectangular evidence.
namespace Policy
open Ground Complete Robust Property CnLaw.Semantics.PropertyRenewal

def fixedByDomain (f : Fact) : Bool := f.term != .statutory

theorem allowed (f : Fact) : fixedByDomain f ∈ admitted f := by
  rcases f with ⟨_,p,_,_⟩
  cases p <;> simp [fixedByDomain, admitted]

theorem dominates (f : Fact) (a : Bool) (ha : a ∈ admitted f)
    (yes : legalAnswer (encode f) a = .yes) :
    legalAnswer (encode f) (fixedByDomain f) = .yes := by
  cases he : fixedByDomain f with
  | false =>
    cases a with
    | false => exact yes
    | true =>
      simp [fixedByDomain] at he
      simp [admitted,he] at ha
  | true =>
    cases a with
    | false => exact strictPreserved (encode f) yes
    | true => exact yes

def works (fs : List Fact) (choose : Fact → Bool) : Prop :=
  fs ≠ [] ∧ ∀ f ∈ fs, choose f ∈ admitted f ∧
    ∀ s, extension (net (encode f) (choose f)) (den s) → has s 0 = true

theorem policyExact (fs : List Fact) :
    check (problem fs) .every .some .every = some true ↔ works fs fixedByDomain := by
  rw [checkExact]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok.1,?_⟩
    intro f hf
    obtain ⟨a,ha,suc⟩ := h f hf
    have e := groundExt (net (encode f) a)
    have yes := (observationExact _ a (solve _) e).mp (suc _ e)
    exact ⟨allowed f,fun s he => (observationExact _ _ s he).mpr (dominates f a ha yes)⟩
  · rintro ⟨ne,h⟩
    refine ⟨⟨ne,fun f _ => ?_⟩,fun f hf => ⟨fixedByDomain f,h f hf⟩⟩
    exact List.ne_nil_of_mem (allowed f)

theorem conditionalButNoCommonId :
    works [day90,seam] fixedByDomain ∧ ¬ uniform (problem [day90,seam]) :=
  ⟨(policyExact _).mp localButNotUniform.1,localButNotUniform.2⟩

-- A pair of feasible records can have infeasible cross-combinations.
def cross : Fact := {seam with term := .statutory}
theorem invalidCrossProduct :
    check (problem [day90,seam]) .every .some .every = some true ∧
    check (problem [day90,seam,cross]) .every .some .every = some false := by decide

theorem missingDomainNotNo :
    check {(problem [day90,seam]) with readings := fun f =>
      if f.term == .statutory then [false] else []} .every .every .every = none ∧
    check (problem [day90]) .every .every .every = some true ∧
    check (problem [day90,seam]) .every .every .every = some false := by decide
end Policy

#print axioms Policy.allowed
#print axioms Policy.dominates
#print axioms Policy.policyExact
#print axioms Policy.conditionalButNoCommonId
#print axioms Policy.invalidCrossProduct
#print axioms Policy.missingDomainNotNo

namespace PairData
open Property Ground Complete Robust Policy
def vals := [false,true]
def allFacts : List Fact :=
  [Timing.early90,.early1,.exactly,.late].flatMap fun t =>
    [Term.statutory,.agreed1,.agreed0].flatMap fun p =>
      vals.flatMap fun w => vals.map fun r => ⟨t,p,w,r⟩

def sameReading (fs : List Fact) : Bool :=
  vals.any fun i => fs.all fun f =>
    (admitted f).contains i && (Cached.family (net (encode f) i)).all (fun s => has s 0)


#eval show IO Unit from do
  let mut total := 0
  let mut localN := 0
  let mut globalN := 0
  let mut condN := 0
  for (x,i) in allFacts.zipIdx do
    for (y,j) in allFacts.zipIdx do
      if i < j then
        let fs := [x,y]
        total := total+1
        let ok := check (problem fs) .every .some .every == some true
        let fixed := sameReading fs
        let byTerm := fs.all (fun f => legalAnswer (encode f) (fixedByDomain f) == .yes)
        if ok != byTerm || (fixed && !ok) then throw (IO.userError "inconsistent policy")
        if ok then localN := localN+1
        if fixed then globalN := globalN+1
        if byTerm then condN := condN+1
        if ok && !fixed then IO.println s!"W {i} {j}"
  IO.println s!"R {total} {localN} {globalN} {condN}"
end PairData

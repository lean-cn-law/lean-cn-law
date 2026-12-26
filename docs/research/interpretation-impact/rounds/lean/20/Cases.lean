namespace Case20
open Parse20 Compile20 Anchored20 Limit20
open CnLaw.Semantics.TortLiabilityBoundaries CnLaw.Semantics.GiftRevocation
open CnLaw.Examples.GuidingCases

def guarded (w : List (Tok Nat)) (facts : List Bool) : Option Bool := do
  let a ← parse w
  if (atoms a).all (fun i => i < facts.length) then
    some (eval (fun i => facts[i]?.getD false) (lower true a))
  else none

theorem badInput :
    parse (w1176 ++ [.read 5]) = none ∧
    parse ([.join .alt] ++ w1176) = none ∧
    guarded w1176 [true,true,true,false] = none := ⟨rfl,rfl,rfl⟩

theorem risk (v r h i g : Bool) :
    guarded w1176 [v,r,h,i,g] =
      some (decide (selfRiskParticipantOutcome v r h i g = .noLiability)) := by
  cases v <;> cases r <;> cases h <;> cases i <;> cases g <;> rfl

theorem classify (v r h i g : Bool) :
    selfRiskParticipantOutcome v r h i g =
      (if v && r && h then
         if i || g then .ordinaryLiability else .noLiability
       else .otherLawApplies) := by
  cases v <;> cases r <;> cases h <;> cases i <;> cases g <;> rfl

theorem gift (x : Gift) :
    guarded w658 [!x.rightsTransferred,x.notarized,x.protectedPurpose] =
      some (atWill x .donor) := by
  rcases x with ⟨d,r,n,p⟩
  cases r <;> cases n <;> cases p <;> rfl

theorem crosswalk (m : Motion) (s : Bool) :
    guarded w90 [true,s] = some (stopDuty ⟨m,s⟩) := by
  cases m <;> cases s <;> rfl

theorem stream (e c a : Bool) :
    guarded w189 [e,c,a] =
      some (decide (route189 {sample189 with activeExclusive := some e, consent := some c, similarElsewhere := some a} ≠ .outside)) := by
  cases e <;> cases c <;> cases a <;> rfl

theorem absent :
    route189 {sample189 with consent := none} = .missing ∧
    assess90 none = none ∧ guarded w90 [true] = none := ⟨rfl,rfl,rfl⟩

-- Fix V=H=true and I=false. The tuple is (risk qualification, gross negligence).
def status (x : Bool × Bool) := selfRiskParticipantOutcome true x.1 true false x.2
def coarse (x : Bool × Bool) (a : Bool) := decide (status x = .noLiability) = a
def detailed (x : Bool × Bool) (a : LiabilityOutcome) := status x = a
def low (x : Bool × Bool) := x.2 = false

theorem distinction :
    (∀ a, image (fun _ => True) coarse a ↔ image low coarse a) ∧
    (∀ a, image low coarse a) ∧
    image (fun _ => True) detailed .ordinaryLiability ∧
    ¬ image low detailed .ordinaryLiability := by
  have yes : ∀ a, image low coarse a := by
    intro a
    cases a
    · exact ⟨(false,false),rfl,rfl⟩
    · exact ⟨(true,false),rfl,rfl⟩
  refine ⟨fun a => ⟨fun _ => yes a,imageMono coarse (fun _ _ => trivial) a⟩,
    yes,⟨(true,true),trivial,rfl⟩,?_⟩
  rintro ⟨⟨r,g⟩,e,p⟩
  change g = false at e
  subst g
  cases r <;> cases p

theorem coupling :
    (∀ b : Bool, ∃ x : Bool × Bool, x.1 = x.2 ∧ x.1 = b) ∧
    (∀ b : Bool, ∃ x : Bool × Bool, x.1 = x.2 ∧ x.2 = b) ∧
    ¬ image (fun x => x.1 = x.2) coarse true ∧
    image (fun _ => True) coarse true := by
  refine ⟨fun b => ⟨(b,b),rfl,rfl⟩,fun b => ⟨(b,b),rfl,rfl⟩,?_,⟨(true,false),trivial,rfl⟩⟩
  rintro ⟨⟨r,g⟩,h,e⟩
  change r = g at h
  subst g
  cases r <;> cases e

theorem sameBit :
    guarded w1176 [true,false,true,false,false] = guarded w1176 [true,true,true,false,true] ∧
    status (false,false) ≠ status (true,true) := ⟨rfl,by decide⟩
end Case20

#print axioms Case20.badInput
#print axioms Case20.risk
#print axioms Case20.classify
#print axioms Case20.gift
#print axioms Case20.crosswalk
#print axioms Case20.stream
#print axioms Case20.absent
#print axioms Case20.distinction
#print axioms Case20.coupling
#print axioms Case20.sameBit

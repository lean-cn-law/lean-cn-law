namespace Replay26
open Cover26 Search26 CnLaw.Examples.GuidingCases CnLaw.Interpretation
def roads : List Encounter := [⟨.walking,false⟩,⟨.haltedByCar,false⟩,⟨.waiting,false⟩,
  ⟨.walking,true⟩,⟨.haltedByCar,true⟩,⟨.waiting,true⟩]
def road (i : Nat) (x : Encounter) := match i with
  | 0 => moving x && !x.signal
  | 1 => !(moving x) && !x.signal
  | 2 => !x.signal
  | _ => moving x
def tri : List (Option Bool) := [none,some false,some true]
def streams : List Stream189 :=
  tri.flatMap fun a => tri.flatMap fun b => tri.flatMap fun c =>
  tri.flatMap fun d => tri.flatMap fun e => tri.flatMap fun f => [⟨a,b,c,d,e,f⟩]
def want (x : Stream189) := route189 x == .mayConsiderBenefit
def reach (x : Stream189) := want x || route189 x == Route189.benefitEvidenceNeeded
def broad (i : Nat) (x : Stream189) := match i with
  | 0 => want x
  | 1 => route189 x == Route189.benefitEvidenceNeeded
  | 2 => reach x
  | _ => x.benefitEstablished == some true
def narrow (i : Nat) (x : Stream189) := match i with
  | 0 => want x
  | 1 => reach x
  | _ => reach x && !(x.benefitEstablished == some false)
def noMix (s : List Nat) := !(s.contains 0 && s.contains 1)
def allOk (_ : List Nat) := true

theorem onRoad (x : Encounter) : x ∈ roads := by
  rcases x with ⟨m,s⟩
  cases m <;> cases s <;> decide
theorem onTri (x : Option Bool) : x ∈ tri := by
  rcases x with _|b
  · decide
  · cases b <;> decide
theorem onStream (x : Stream189) : x ∈ streams := by
  rcases x with ⟨a,b,c,d,e,f⟩
  unfold streams
  simp only [List.mem_flatMap]
  exact ⟨a,onTri a,b,onTri b,c,onTri c,d,onTri d,e,onTri e,f,onTri f,by simp⟩
theorem universal {K X : Type} (p : List X) (all : ∀ x, x ∈ p)
    (a : X → Prop) (b : K → X → Prop) (pool : List K) : representative a b pool p :=
  fun x => ⟨x,all x,Iff.rfl,fun _ _ => Iff.rfl⟩
theorem exactRoad : gen [0,1,2,3] (runCheck stopDuty road allOk roads) = [[2],[0,1]] := by decide
theorem lostRoad : gen [0,1,2,3] (runCheck stopDuty road noMix roads) = [[2]] := by decide
theorem lostSign : gen [0,1,2,3] (runCheck stopDuty road allOk [gc90]) = [[2],[1]] := by decide
theorem sameSample : want sample189 = reach sample189 ∧
    narrow 2 sample189 = want sample189 := by decide
theorem distinguish :
    let x := {sample189 with benefitEstablished := none}
    want x = false ∧ narrow 2 x = true ∧ reach x = true := by decide
theorem correctSplit (x : Stream189) :
    reach x = true ↔ broad 0 x = true ∨ broad 1 x = true := by
  simp [reach,broad]
end Replay26
open CnLaw.Examples.GuidingCases
#eval "road:" ++ toString (Search26.gen [0,1,2,3] (Search26.runCheck stopDuty Replay26.road Replay26.allOk Replay26.roads))
#eval "wide:" ++ toString (Search26.gen [0,1,2,3] (Search26.runCheck Replay26.reach Replay26.broad Replay26.allOk Replay26.streams))
#eval "narrow:" ++ toString (Search26.gen [0,1,2] (Search26.runCheck Replay26.want Replay26.narrow Replay26.allOk Replay26.streams))
#eval "single:" ++ toString (Search26.gen [0,1,2] (Search26.runCheck Replay26.want Replay26.narrow Replay26.allOk [sample189]))
#eval "counts:" ++ toString [Replay26.streams.length,(Replay26.streams.filter Replay26.reach).length,(Replay26.streams.filter Replay26.want).length]

#print axioms Replay26.onRoad
#print axioms Replay26.onTri
#print axioms Replay26.onStream
#print axioms Replay26.universal
#print axioms Replay26.exactRoad
#print axioms Replay26.lostRoad
#print axioms Replay26.lostSign
#print axioms Replay26.sameSample
#print axioms Replay26.distinguish
#print axioms Replay26.correctSplit

import Integrated
import Earlier
import Progress
namespace Pilot40
open Cert40 Intake40 Source40 Text31 Feed31 Lex31 CnLaw.Examples.GuidingCases
/-- G90 is a synthetic routing token to an existing narrow rule,
    not an independent natural language translation. -/
def d : Front Unit Key Key :=
  ⟨[⟨'G',"90".toList,()⟩],"G90".toList,fun _ => [Feed31.stop],Text16.Phrase.atom⟩
def bits (w : Encounter) : Key → Bool
  | .moving => moving w
  | .stationary => !moving w
  | .signal => w.signal
  | _ => false
def facts (w : Encounter) : Key → Prop
  | .moving => w.motion = .walking
  | .stationary => w.motion ≠ .walking
  | .signal => w.signal = true
  | _ => False
def all : List Encounter := [Motion.walking,.haltedByCar,.waiting].flatMap
  fun m => [⟨m,false⟩,⟨m,true⟩]
def tag : Head := ⟨"G90",.duty,.stop⟩
def wanted (w : Encounter) (h : Head) := stopDuty w = true ∧ h = tag
def trace : Trace Bool Bool Bool :=
  ⟨[false,true],fun i r => i == r,fun q i => q == i⟩
def stamps (w : Encounter) (q : Bool) := if q then w.signal else !w.signal
def fixed (x : Bool) : Encounter := ⟨.waiting,x⟩
def runner (x : Encounter) := result d (bits x)

theorem atom (w : Encounter) (k : Key) : bits w k = true ↔ facts w k := by
  obtain ⟨m,b⟩ := w
  cases k <;> simp [facts,bits,moving]

theorem computed (w : Encounter) :
    runner w = if w.signal then [] else [tag] := by
  obtain ⟨m,b⟩ := w
  cases m <;> cases b <;> decide

theorem matchUp (w : Encounter) (h : Head) : reading d (facts w) h ↔ wanted w h := by
  rw [← compileCorrect d _ (bits w) (atom w)]
  change h ∈ runner w ↔ _
  rw [computed]
  obtain ⟨m,b⟩ := w
  cases m <;> cases b <;> simp [wanted,stopDuty]

theorem replay (s : Bool) :
    ∀ a, (∃ w : Encounter, w.signal = s ∧ wanted w a) ↔ a ∈ emit runner [fixed s] := by
  refine Integrated40.release (fun w : Encounter => w.signal = s) id wanted
    (fun _ => d) facts bits trace (fun q r => q = r) all [fixed s]
    [false,true] [[false]] stamps (fun _ => s) ?_ ?_ ⟨fixed s,List.mem_cons_self⟩
    ?_ ?_ (fun w _ => atom w) (fun w a _ => (matchUp w a).mpr)
    (fun w a _ _ => (matchUp w a).mp) ?_
  · rintro ⟨m,b⟩ _
    cases m <;> cases b <;> decide
  · intro x member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨_,rfl,rfl⟩
  · rintro q i _ ⟨r,h,rfl⟩
    exact beq_iff_eq.mpr (beq_iff_eq.mp h).symm
  · intro w e
    refine ⟨[false],List.mem_cons_self,?_⟩
    intro q _ clean
    cases q with
    | false => exact False.elim (clean ⟨false,rfl,List.mem_cons_self⟩)
    | true => simp [fits,stamps,e]
  · intro x _ z _ diff c cm b bm
    have ms : masks trace [false,true] [[false]] = [[true]] := by decide
    rw [ms] at cm bm
    obtain rfl := List.mem_singleton.mp cm
    obtain rfl := List.mem_singleton.mp bm
    refine ⟨true,List.mem_cons_self,List.mem_cons_self,fun eq => diff ?_⟩
    change x.signal = z.signal at eq
    change (fun a => a ∈ runner x) = (fun a => a ∈ runner z)
    rw [computed,computed,eq]

theorem twoSignals : emit runner [fixed false] = [tag] ∧
    emit runner [fixed true] = [] ∧ all.length = 6 ∧
    hi (Panel.mk all (masks trace [false,true] [[false]]) (fits stamps (fun _ => false))
      [fixed false]) = [⟨.walking,false⟩,⟨.haltedByCar,false⟩,⟨.waiting,false⟩] := by decide

/-- R31 has two tokenizations and the same head on each. -/
def phrase : Front Lex31.Tag Key Key :=
  ⟨lexicon,modeSpan,parseHere,Text16.Phrase.atom⟩
theorem twoParses : result phrase (fun _ => true) = [ordinary.1,ordinary.1] ∧
    (result phrase (fun _ => true)).eraseDups = [ordinary.1] ∧
    result phrase (fun _ => false) = [] := by decide

def pairRows := Stop40.collisions [false,true] id (fun _ => ())
def changed (xy : Bool × Bool) (q : Bool) := q && (xy.1 != xy.2)
theorem pairRun : pairRows = [(true,false)] ∧
    (match Stop40.solve changed [false] pairRows with
      | .error a => a = (true,false) | .ok _ => False) ∧
    (match Stop40.solve changed [false,true] pairRows with
      | .ok qs => qs = [true] | .error _ => False) := by exact ⟨rfl,rfl,rfl⟩
end Pilot40

#print axioms Pilot40.atom
#print axioms Pilot40.computed
#print axioms Pilot40.matchUp
#print axioms Pilot40.replay
#print axioms Pilot40.twoSignals
#print axioms Pilot40.twoParses
#print axioms Pilot40.pairRun

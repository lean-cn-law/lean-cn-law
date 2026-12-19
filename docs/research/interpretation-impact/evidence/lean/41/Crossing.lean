import Link
import Order
import Pinned
namespace Crossing41
open CnLaw.Examples.GuidingCases Text31 Feed31 Env41 Source40 Link41
def tag : Head := Feed31.stop.1
def target (w : Encounter) (a : Head) :=
  (w.motion = .walking ∨ w.motion = .haltedByCar ∨ w.motion = .waiting) ∧
  w.signal ≠ true ∧ a = tag
def span : Front Nat Key Key :=
  ⟨[⟨'通',['行'],0⟩,⟨'或',['者'],1⟩,⟨'停',['留'],2⟩],
    "通行或者停留".toList,(fun s => if s = [0,1,2] then [Feed31.stop] else []),Text16.Phrase.atom⟩
def fact (w : Encounter) : Key → Prop
  | .moving => w.motion = .walking
  | .stationary => w.motion = .haltedByCar ∨ w.motion = .waiting
  | .signal => w.signal = true
  | _ => False
def code (w : Encounter) : Key → Bool
  | .moving => moving w
  | .stationary => !moving w
  | .signal => w.signal
  | _ => false
theorem atoms (w : Encounter) (k : Key) : code w k = true ↔ fact w k := by
  obtain ⟨m,s⟩ := w
  cases m <;> cases k <;> simp [code,fact,moving]
def run (w : Encounter) := result span (code w)
theorem compute (w : Encounter) : run w = if w.signal then [] else [tag] := by
  obtain ⟨m,s⟩ := w
  cases m <;> cases s <;> decide
theorem readAt (w : Encounter) (a : Head) :
    reading span (fact w) a ↔ w.signal = false ∧ a = tag := by
  rw [←compileCorrect _ _ _ (atoms w)]
  change a ∈ run w ↔ _
  rw [compute]
  cases w.signal <;> simp
theorem baseline (w : Encounter) (a : Head) :
    target w a ↔ stopDuty w = true ∧ a = tag := by
  obtain ⟨m,s⟩ := w
  cases m <;> cases s <;> simp [target,stopDuty]

/-- A positive answer is required at the original scenario. A single
    negative observation is inherited by all invited situations. -/
def book : Book (Encounter × Head) Unit :=
  ⟨fun _ => False,
    fun p x => x = (invited,tag) ∧ ∃ y, p y ∧ y.1.signal = true,
    fun x => x.2 = tag ∧ x.1 ≠ invited,fun _ x => x = (gc90,tag)⟩
theorem sourced : Env41.fits book (scope (fun _ => True) target) := by
  refine ⟨fun _ h => h.elim,?_,?_,?_⟩
  · intro p x rule incl
    obtain ⟨_,y,m,e⟩ := rule
    exact ((incl y m).2.2.1 e).elim
  · intro x h
    exact ⟨h.2.2.2,fun e => h.2.2.1 (by rw [e]; rfl)⟩
  · exact fun _ => ⟨(gc90,tag),rfl,trivial,Or.inr (Or.inl rfl),Bool.false_ne_true,rfl⟩

theorem excluded : rejects book (report id (fun _ => span) fact) := by
  rintro ⟨w,a⟩ n f _
  have hx : hull book f (· = (w,a)) (w,a) := .base (.inr (.inr rfl))
  by_cases same : a = tag
  · have s : w.signal = true := by
      cases e : w.signal with
      | false => exact (n ((readAt w a).mpr ⟨e,same⟩)).elim
      | true => rfl
    refine ⟨(invited,tag),?_,fun h => h.2 rfl⟩
    exact .step (P := (· = (w,a))) ⟨rfl,(w,a),rfl,s⟩ (by rintro _ rfl; exact hx)
  · exact ⟨(w,a),hx,fun h => same h.1⟩

def six := [Motion.walking,.haltedByCar,.waiting].flatMap
  fun m => [Encounter.mk m false,Encounter.mk m true]
def p : Cert40.Panel Encounter Unit := ⟨six,[[]],fun _ _ => true,[gc90]⟩
theorem release90 :
    ∀ a, (∃ w, True ∧ target w a) ↔ a ∈ Cert40.emit run [gc90] := by
  refine Link41.release p _ id target (fun _ => span) fact code ?_
    (fun w _ => atoms w) book sourced excluded ?_ ?_
  · refine ⟨?_,fun _ _ => ⟨(fun _ => True),⟨[],List.mem_cons_self,by simp⟩,
      fun _ h => (h trivial).elim⟩,?_⟩
    · rintro ⟨m,s⟩ _
      cases m <;> cases s <;> decide
    · exact fun x _ => ⟨x,trivial,rfl⟩
  · intro w a _ _ h
    obtain ⟨e,k⟩ := (readAt w a).mp h
    apply (baseline w a).mpr
    exact ⟨by unfold stopDuty; cases w.motion <;> simp [e],k⟩
  · decide

def relation : Order41.Frame Encounter :=
  ⟨fun x y => x.signal = y.signal,fun _ => rfl,fun a b => a.trans b,
    fun _ => False,fun _ => True,fun _ _ => trivial,fun _ h => h,fun _ _ => trivial⟩
theorem oneQuestion (q : Encounter → Prop) :
    Order41.decides relation (fun w => stopDuty w = true) q ↔
      ∃ w, q w ∧ w.signal = true := by
  have neg (w : Encounter) : Order41.hole relation (fun x => stopDuty x = true) w ↔
      w.signal = true := by
    obtain ⟨m,s⟩ := w
    cases m <;> cases s <;> simp [Order41.hole,relation,stopDuty]
  rw [Order41.exact]
  constructor
  · rintro (n|h)
    · exact (n fun _ u => u.elim).elim
    · obtain ⟨z,e,a,_⟩ := h invited ((neg _).mpr rfl)
      exact ⟨z,e,Eq.symm a⟩
  · rintro ⟨z,e,a⟩
    exact Or.inr fun x h =>
      ⟨z,e,((neg x).mp h).trans a.symm,z,(neg _).mpr a,rfl⟩

theorem stopLoss :
    target gc90 tag ∧ moving gc90 = false ∧
      ¬target invited tag ∧ stopDuty invited = false := by
  rw [baseline,baseline]
  simp [stopDuty,gc90,moving,invited]
end Crossing41

#print axioms Crossing41.atoms
#print axioms Crossing41.compute
#print axioms Crossing41.readAt
#print axioms Crossing41.baseline
#print axioms Crossing41.sourced
#print axioms Crossing41.excluded
#print axioms Crossing41.release90
#print axioms Crossing41.oneQuestion
#print axioms Crossing41.stopLoss

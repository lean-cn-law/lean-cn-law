namespace Property
open Ground Complete Robust CnLaw.Semantics.PropertyRenewal

def legalAnswer (c : RefusalCase) (alt : Bool) :=
  if alt then refusalNoticeAlternative c else refusalNotice c
def endpoint (c : RefusalCase) : Prop :=
  c.period = .agreed 0 ∧ c.noticeLeadDays = some 0
instance (c : RefusalCase) : Decidable (endpoint c) := by unfold endpoint; infer_instance

-- This equivalence concerns the projection "has yes been proved?".
-- It does not conflate an unknown outcome with a verified negative.
theorem yesBoth (a b : CnLaw.Semantics.PropertyRenewal.Evidence) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by cases a <;> cases b <;> decide

theorem strictPreserved (c : RefusalCase) (h : refusalNotice c = .yes) :
    refusalNoticeAlternative c = .yes := by
  unfold refusalNoticeAlternative
  split
  · simp only [refusalNotice,yesBoth] at h
    simp only [yesBoth]
    exact ⟨h.1,by cases e : c.noticePhase <;> simp_all [beforeE,beforeOrAtE],h.2.2⟩
  · exact h

theorem differenceExactly (c : RefusalCase) :
    (refusalNoticeAlternative c = .yes ∧ refusalNotice c ≠ .yes) ↔
    endpoint c ∧ c.noticePhase = .atExpiry ∧ refusalDuty c = .yes ∧
      refusalNoticeCore c = .yes := by
  by_cases e : endpoint c
  · simp only [endpoint] at e
    cases ee : c.noticePhase <;> simp [refusalNoticeAlternative,refusalNotice,yesBoth,endpoint,e,ee,beforeE,beforeOrAtE] <;> grind
  · unfold endpoint at e
    simp [refusalNoticeAlternative,e,endpoint]

def phaseTest (c : RefusalCase) (alt : Bool) :=
  if alt && decide (endpoint c) then beforeOrAtE c.noticePhase else beforeE c.noticePhase
def net (c : RefusalCase) (alt : Bool) : Graph 2 :=
  Adapt.challenge (decide (refusalDuty c = .yes) && decide (refusalNoticeCore c = .yes))
    (!decide (phaseTest c alt = .yes))

theorem challengeYes (b a : Bool) (s : Marks 2)
    (e : extension (Adapt.challenge b a) (den s)) :
    has s 0 = true ↔ b = true ∧ a = false := by
  rw [LegislationExperiment.challengeUnique b a s e]
  cases b <;> cases a <;> decide

theorem observationExact (c : RefusalCase) (alt : Bool) (s : Marks 2)
    (h : extension (net c alt) (den s)) :
    has s 0 = true ↔ legalAnswer c alt = .yes := by
  unfold net at h
  rw [challengeYes _ _ s h]
  cases alt <;> by_cases he : endpoint c <;> unfold endpoint at he <;>
    simp [legalAnswer,phaseTest,endpoint,refusalNoticeAlternative,refusalNotice,he,yesBoth] <;> grind

-- Phase and lead belong to ONE event. Do not take their Cartesian product.
inductive Timing where | early90 | early1 | exactly | late
  deriving DecidableEq, Repr
inductive Term where | statutory | agreed1 | agreed0
  deriving DecidableEq, Repr
structure Fact where
  timing : Timing
  term : Term
  written : Bool
  recipient : Bool
  deriving DecidableEq, Repr

def encode (f : Fact) : RefusalCase :=
  { refusalBase with
    noticePhase := match f.timing with
      | .early90 | .early1 => .before
      | .exactly => .atExpiry
      | .late => .after
    noticeLeadDays := some (match f.timing with
      | .early90 => 90
      | .early1 => 1
      | .exactly => 0
      | .late => -1)
    period := match f.term with
      | .statutory => .statutory
      | .agreed1 => .agreed 1
      | .agreed0 => .agreed 0
    writtenNotice := if f.written then .yes else .no
    ownersOrCommittee := if f.recipient then .yes else .no }
def admitted (f : Fact) := if f.term == .statutory then [false] else [false,true]

theorem alternativeScope (f : Fact) :
    true ∈ admitted f ↔ agreedNoticeDomain (encode f) := by
  rcases f with ⟨t,p,w,r⟩
  cases p <;> simp [admitted,agreedNoticeDomain,encode,refusalDuty,refusalBase,beforeE,both]

theorem totalAnswer (f : Fact) (a : Bool) : legalAnswer (encode f) a ≠ .unknown := by
  rcases f with ⟨t,p,w,r⟩
  cases t <;> cases p <;> cases w <;> cases r <;> cases a <;> decide

def seam : Fact := ⟨.exactly,.agreed0,true,true⟩
theorem onlySplit (f : Fact) :
    legalAnswer (encode f) false ≠ legalAnswer (encode f) true ↔ f = seam := by
  rcases f with ⟨t,p,w,r⟩
  cases t <;> cases p <;> cases w <;> cases r <;> decide

def problem (fs : List Fact) : Problem Fact Bool 2 :=
  ⟨fs,admitted,fun f a => net (encode f) a,fun _ _ s => has s 0⟩

theorem stableYes (fs : List Fact) :
    robust (problem fs) true ↔
      fs ≠ [] ∧ ∀ f ∈ fs, refusalNotice (encode f) = .yes := by
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok.1,?_⟩
    intro f hf
    have e := groundExt (net (encode f) false)
    exact (observationExact _ false (solve _) e).mp
      (h f false (solve _) ⟨hf,by simp [problem,admitted]; split <;> simp,e⟩)
  · rintro ⟨ne,h⟩
    refine ⟨⟨ne,fun f _ => ?_⟩,?_⟩
    · simp [problem,admitted]; split <;> simp
    · rintro f a s ⟨hf,_,e⟩
      apply (observationExact _ a s e).mpr
      cases a
      · exact h f hf
      · exact strictPreserved _ (h f hf)

def day90 : Fact := ⟨.early90,.statutory,true,true⟩
theorem localButNotUniform :
    check (problem [day90,seam]) .every .some .every = some true ∧
    ¬uniform (problem [day90,seam]) := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,i,h⟩
  cases i with
  | true =>
    have bad : true ∈ admitted day90 := (h day90 (by simp [problem])).1
    exact (by decide : true ∉ admitted day90) bad
  | false =>
    have bad := (h seam (by simp [problem])).2 (solve _) (groundExt _)
    have no : has (solve (net (encode seam) false)) 0 ≠ true := by decide
    exact no bad

theorem cannotSettleByFacts (asks : Type) (q : asks → Fact → Bool) :
    ∀ qs, ¬Evidence.knows
      (fun a : Bool => legalAnswer (encode seam) a) (fun j (_ : Bool) => q j seam) qs :=
  Evidence.hiddenSplit _ _ false true (fun _ => rfl) (by decide)
end Property

namespace Property
open Ground Complete Robust CnLaw.Semantics.PropertyRenewal

theorem stableNo (fs : List Fact) :
    robust (problem fs) false ↔
      fs ≠ [] ∧ ∀ f ∈ fs, refusalNoticeAlternative (encode f) ≠ .yes := by
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok.1,?_⟩
    intro f hf yes
    have find : ∃ a ∈ admitted f, legalAnswer (encode f) a = .yes := by
      by_cases t : f.term = .statutory
      · refine ⟨false,by simp [admitted,t],?_⟩
        simpa [refusalNoticeAlternative,encode,t,legalAnswer] using yes
      · exact ⟨true,by simp [admitted,t],yes⟩
    obtain ⟨a,m,w⟩ := find
    have e := groundExt (net (encode f) a)
    have pos := (observationExact _ a (solve _) e).mpr w
    have neg := h f a (solve _) ⟨hf,m,e⟩
    exact Bool.false_ne_true (neg.symm.trans pos)
  · rintro ⟨ne,h⟩
    refine ⟨⟨ne,fun f _ => ?_⟩,?_⟩
    · simp [problem,admitted]; split <;> simp
    · rintro f a s ⟨hf,_,e⟩
      apply Bool.eq_false_iff.mpr
      intro yes
      have pos := (observationExact _ a s e).mp yes
      cases a with
      | false => exact h f hf (strictPreserved _ pos)
      | true => exact h f hf pos
end Property

namespace Money
open Freight
abbrev Input := Finding Nat
structure State where
  special : Input
  agreed : Input
  supplement : Input
  cap : Input
  deriving DecidableEq, Repr

def observe (x : State) : AmountAssessment × Finding Nat :=
  let a := assessAmount x.special x.agreed x.supplement (.known 11000) x.cap
  (a,boundedAmount a)
def seed (v : Input) : State := ⟨.missing,.missing,v,.unavailable⟩
def update (s : State) (j : Bool × Input) :=
  if j.1 then {s with agreed := j.2} else {s with special := j.2}

theorem hiddenNow (a b : Input) : observe (seed a) = observe (seed b) := rfl
theorem hiddenOneStep (a b : Input) (j : Bool × Input) :
    observe (update (seed a) j) = observe (update (seed b) j) := by
  rcases j with ⟨i,f⟩
  cases i <;> cases f <;> rfl

def clearBoth : List (Bool × Input) := [(false,.unavailable),(true,.unavailable)]
theorem twoSteps :
    (observe (clearBoth.foldl update (seed .unavailable))).2 = .known 11000 ∧
    (observe (clearBoth.foldl update (seed (.known 10000)))).2 = .known 10000 := by decide

theorem futureSplit : ¬ Evidence.future observe update (seed .unavailable) (seed (.known 10000)) := by
  intro eq
  have wrong := congrArg Prod.snd (eq clearBoth)
  rw [twoSteps.1,twoSteps.2] at wrong
  contradiction

theorem latentEveryAmount (n : Nat) :
    (observe (clearBoth.foldl update (seed (.known n)))).2 = .known n := rfl

theorem noSafeLoss {K : Type} (summary : State → K)
    (out : ∀ x y, summary x = summary y → observe x = observe y)
    (step : ∀ x y, summary x = summary y → ∀ j, summary (update x j) = summary (update y j))
    (a b : Nat) (eq : summary (seed (.known a)) = summary (seed (.known b))) : a = b := by
  have same := Evidence.safeSummary observe update summary out step _ _ eq
  have h := congrArg Prod.snd (same clearBoth)
  rw [latentEveryAmount,latentEveryAmount] at h
  exact Finding.known.inj h
end Money

namespace Crossing
open Ground Complete Robust GC
inductive Question where | motion | signal
  deriving DecidableEq, Repr
def ask (q : Question) (e : Encounter) : Bool :=
  match q with
  | .motion => moving e
  | .signal => e.signal

theorem signalExact (qs : List Question) :
    Evidence.knows stopDuty ask qs ↔ Question.signal ∈ qs := by
  constructor
  · intro h
    obtain ⟨j,mem,diff⟩ := (Evidence.pairCover _ _ _).mp h gc90 invited (by decide)
    cases j with
    | motion => exact False.elim (diff rfl)
    | signal => exact mem
  · intro mem x y h
    have eq := h .signal mem
    rcases x with ⟨a,u⟩
    rcases y with ⟨b,v⟩
    change u = v at eq
    cases a <;> cases b <;> simp [stopDuty,eq]

def graph (e : Encounter) := Adapt.challenge true e.signal
def instance90 (es : List Encounter) : Problem Encounter Unit 2 :=
  ⟨es,fun _ => [()],fun e _ => graph e,fun _ _ s => has s 0⟩

theorem gcExact (e : Encounter) (s : Marks 2) (ext : extension (graph e) (den s)) :
    has s 0 = stopDuty e := by
  rw [LegislationExperiment.challengeUnique true e.signal s ext]
  rcases e with ⟨m,b⟩
  cases m <;> cases b <;> decide

theorem stopInvariant (e : Encounter) : graph (stoppedByApproach e) = graph e ∧
    stopDuty (stoppedByApproach e) = stopDuty e := by
  rcases e with ⟨m,b⟩
  cases m <;> exact ⟨rfl,rfl⟩

theorem motionMissing :
    check (instance90 [gc90,invited]) .every .every .every = some false ∧
    check (instance90 [gc90,invited]) .some .some .some = some true ∧
    check (instance90 [gc90,⟨.waiting,false⟩]) .every .every .every = some true := by decide
end Crossing
namespace Minimal
open Property CnLaw.Semantics.PropertyRenewal
abbrev Row := Fact × Bool
def admittedRow (x : Row) : Prop := x.2 ∈ admitted x.1
instance (x : Row) : Decidable (admittedRow x) := by unfold admittedRow; infer_instance
def answer (x : Row) := legalAnswer (encode x.1) x.2
-- Fixed vocabulary: timing, term, writing, recipient and reading.
def agree (j : Fin 5) (x y : Row) : Bool :=
  match j.val with
  | 0 => x.1.timing == y.1.timing
  | 1 => x.1.term == y.1.term
  | 2 => x.1.written == y.1.written
  | 3 => x.1.recipient == y.1.recipient
  | _ => x.2 == y.2
def settles (qs : List (Fin 5)) : Prop :=
  ∀ x y, admittedRow x → admittedRow y →
    (∀ j ∈ qs, agree j x y = true) → answer x = answer y

def basic : Fact := ⟨.early1,.agreed1,true,true⟩
def yesRow (j : Fin 5) : Row := if j.val == 4 then (seam,true) else (basic,false)
def noRow (j : Fin 5) : Row :=
  match j.val with
  | 0 => ({basic with timing := .late},false)
  | 1 => ({basic with term := .statutory},false)
  | 2 => ({basic with written := false},false)
  | 3 => ({basic with recipient := false},false)
  | _ => (seam,false)

theorem eachNeeded : ∀ j,
    admittedRow (yesRow j) ∧ admittedRow (noRow j) ∧
    answer (yesRow j) = .yes ∧ answer (noRow j) = .no ∧
    ∀ k, k ≠ j → agree k (yesRow j) (noRow j) = true := by decide

theorem exactQuestions (qs : List (Fin 5)) :
    settles qs ↔ ∀ j, j ∈ qs := by
  constructor
  · intro h j
    apply Classical.byContradiction
    intro miss
    obtain ⟨a,b,c,d,rest⟩ := eachNeeded j
    have wrong := h _ _ a b (fun k hk => rest k (fun eq => miss (eq ▸ hk)))
    rw [c,d] at wrong
    contradiction
  · intro all x y _ _ same
    have t : x.1.timing = y.1.timing := eq_of_beq (same 0 (all 0))
    have p : x.1.term = y.1.term := eq_of_beq (same 1 (all 1))
    have w : x.1.written = y.1.written := eq_of_beq (same 2 (all 2))
    have r : x.1.recipient = y.1.recipient := eq_of_beq (same 3 (all 3))
    have a : x.2 = y.2 := eq_of_beq (same 4 (all 4))
    rcases x with ⟨⟨_,_,_,_⟩,_⟩
    rcases y with ⟨⟨_,_,_,_⟩,_⟩
    simp only at t p w r a
    subst_vars
    rfl

theorem minimumFive (qs : List (Fin 5)) (h : settles qs) : 5 ≤ qs.length := by
  have sub : List.finRange 5 ⊆ qs := fun j _ => (exactQuestions qs).mp h j
  simpa only [List.length_finRange] using (List.nodup_finRange 5).length_le_of_subset sub

theorem fiveSuffice : settles (List.finRange 5) :=
  (exactQuestions _).mpr List.mem_finRange
end Minimal

#print axioms Property.yesBoth
#print axioms Property.strictPreserved
#print axioms Property.differenceExactly
#print axioms Property.challengeYes
#print axioms Property.observationExact
#print axioms Property.alternativeScope
#print axioms Property.totalAnswer
#print axioms Property.onlySplit
#print axioms Property.stableYes
#print axioms Property.localButNotUniform
#print axioms Property.cannotSettleByFacts
#print axioms Property.stableNo
#print axioms Money.hiddenNow
#print axioms Money.hiddenOneStep
#print axioms Money.twoSteps
#print axioms Money.futureSplit
#print axioms Money.latentEveryAmount
#print axioms Money.noSafeLoss
#print axioms Crossing.signalExact
#print axioms Crossing.gcExact
#print axioms Crossing.stopInvariant
#print axioms Crossing.motionMissing
#print axioms Minimal.eachNeeded
#print axioms Minimal.exactQuestions
#print axioms Minimal.minimumFive
#print axioms Minimal.fiveSuffice

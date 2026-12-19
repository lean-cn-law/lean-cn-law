namespace Applications38
open CnLaw.Interpretation CnLaw.Examples.GuidingCases Applications36 Upper38 Fault38

/-- A conclusion on the list persists under every individually eligible addition
from the declared envelope exactly when all such additions agree. -/
theorem stability {C : Type} (ls : List (Candidate C)) (day : Nat) (c : C)
    (u : Candidate C → Prop) (p : Prop) (h : ConclusionAt ls day c p) :
    (∀ t, u t → t.eligibleAt day c → (t.holds c ↔ p)) ↔
      ∀ t, u t → t.eligibleAt day c → ConclusionAt (t::ls) day c p := by
  constructor
  · intro uni t ut et
    obtain ⟨v,m,e⟩ := h.1
    refine ⟨⟨v,List.mem_cons_of_mem _ m,e⟩,?_⟩
    intro a ma el
    rcases List.mem_cons.mp ma with rfl|z
    · exact uni _ ut et
    · exact h.2 _ z el
  · exact fun extend t ut et => (extend t ut et).2 t List.mem_cons_self et

theorem outsideRegister :
    ConclusionAt [yes] 20200101 true True ∧
    ¬ (∀ t : Candidate Bool, (t = yes ∨ t = no) → t.eligibleAt 20200101 true →
          (t.holds true ↔ True)) := by
  refine ⟨narrowOnly.1,?_⟩
  intro trusted
  have b : no.eligibleAt 20200101 true := (eligibility ..).mpr (by decide)
  exact Bool.false_ne_true ((trusted no (.inr rfl) b).mpr trivial)

def registered90 (e : Encounter) := stopDuty e = true
theorem official90 : legal (fun e => e.signal = false) (fun e => e.signal = true)
    registered90 := by
  constructor
  · intro e h; simp [registered90,stop,h]
  · intro e h; simp [registered90,stop,h]

def partial90 (w : Bool) (e : Encounter) :=
  if w then moving e && !e.signal else stopDuty e
def lost90 (e : Encounter) := e.motion ≠ .walking

theorem common90 :
    (∃ y, fits partial90 (fun _ => True) lost90 false y ∧
      fits partial90 (fun _ => True) (fun _ => False) true y) ∧
    partial90 false gc90 ≠ partial90 true gc90 ∧
    partial90 false ⟨.waiting,false⟩ ≠ partial90 true ⟨.waiting,false⟩ := by
  refine ⟨(collision ..).mpr ?_,by decide,by decide⟩
  rintro ⟨m,s⟩ _ clean _
  cases m <;> simp [lost90,partial90,stop,moving] at *

/-- The permission is projected only on the fixed complete background. -/
def routeD (d : Bool) := route189 {sample189 with lossHardToDetermine := some d}
def triggeredD (d : Bool) := routeD d = .mayConsiderBenefit
theorem originalD (d : Bool) : triggeredD d ↔ d = true := by
  unfold triggeredD
  cases d <;> decide

theorem widerD :
    legal (fun d => d = true) (fun _ => False) triggeredD ∧
    legal (fun d : Bool => d = true) (fun _ => False) (fun _ => True) ∧
    ¬triggeredD false ∧
    route189 {sample189 with lossHardToDetermine := none} = .missing ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded := by
  exact ⟨⟨fun d => (originalD d).mpr,fun _ h => h.elim⟩,
         ⟨fun _ _ => trivial,fun _ h => h.elim⟩,by unfold triggeredD; decide,by decide,by decide⟩

theorem notNecessary :
    ¬ (∀ v : Bool → Prop, legal (fun d => d = true) (fun _ => False) v →
       ∀ d, v d → d = true) :=
  fun close => Bool.false_ne_true (close _ widerD.2.1 false trivial)

def situation (x : Facts) := x.1 = true ∧ x.2.1 = true ∧ x.2.2.1 = true
def offence (x : Facts) := x.2.2.2.1 = true ∨ x.2.2.2.2 = true
def accept (x : Facts) := situation x ∧ ¬offence x
def exclude (x : Facts) := situation x ∧ offence x
def program (x : Facts) :=
  let (v,r,p,i,g) := x
  exempt v r p i g = true

theorem riskBase (x : Facts) : program x ↔ accept x := by
  obtain ⟨v,r,p,i,g⟩ := x
  simp [program,risk,accept,situation,offence,and_assoc]

theorem official1176 : legal accept exclude program := by
  exact ⟨fun x => (riskBase x).mpr,fun x no y => ((riskBase x).mp y).2 no.2⟩

theorem onlyPath :
    (∀ v, legal accept exclude v → ∀ x, situation x → (v x ↔ program x)) ∧
    ∃ x, ¬ situation x ∧ ¬program x ∧ ∃ v, legal accept exclude v ∧ v x := by
  have dis : ∀ x, accept x → ¬exclude x := fun _ h n => h.2 n.2
  constructor
  · intro v ok x d
    constructor
    · intro yes
      exact (riskBase x).mpr ⟨d,fun h => ok.2 x ⟨d,h⟩ yes⟩
    · exact fun y => ok.1 _ ((riskBase _).mp y)
  · let z : Facts := (true,false,true,false,false)
    have nz : ¬situation z := by unfold situation; decide
    refine ⟨z,nz,fun c => nz ((riskBase _).mp c).1,?_⟩
    exact (openGap accept exclude dis z).1.mpr fun e => nz e.1

theorem scopeCheck :
    (∀ v, legal accept exclude v → ¬v (true,true,true,true,false)) ∧
    exempt true true true false false = true :=
  ⟨fun _ ok => ok.2 _ ⟨⟨rfl,rfl,rfl⟩,.inl rfl⟩,by decide⟩

end Applications38

#print axioms Applications38.stability
#print axioms Applications38.outsideRegister
#print axioms Applications38.official90
#print axioms Applications38.common90
#print axioms Applications38.originalD
#print axioms Applications38.widerD
#print axioms Applications38.notNecessary
#print axioms Applications38.riskBase
#print axioms Applications38.official1176
#print axioms Applications38.onlyPath
#print axioms Applications38.scopeCheck

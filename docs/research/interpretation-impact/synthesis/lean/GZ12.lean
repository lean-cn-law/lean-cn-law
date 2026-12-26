import CasePort
import S4Master

/- Additional public calibration: Ganzhou 2023 no. 12.
   Treat only findings in the public decision as observed. The controlled
   grades, amounts, and evidence tables below are not imputed to bidders. -/
namespace S4GZ
open RuleGauge RuleGauge.Route RuleGauge.Party RuleGauge.Contest S4Proc

-- The responsible party must supply a complete assignment and qualification
-- record. A shared document or an excellent score cannot discharge this.
theorem distinctObligations (c : Consortium) (anchor : Nat) (rs : Nat → List Party.Record)
    (h : c.formed anchor rs = some true) (pay : Party.Bid → Bool) :
    (∀ m ∈ c.members, qualifiedAt m anchor (rs m.id) = some true) ∧
    qualifiedCount pay [.team c.members] ≤ 1 :=
  ⟨formed_needs_all _ _ _ h,team_counts_once _ _⟩

-- A grade is a minimum over a nonempty matching class, never an
-- existential scoring entitlement. Includes arbitrary extra credentials.
theorem gradeThreshold (w k t : Nat) (xs : List Credential) :
    (∃ n, grade w k xs = some n ∧ t ≤ n) ↔
      (∃ c ∈ xs, c.work = w ∧ c.category = k) ∧
      ∀ c ∈ xs, c.work = w → c.category = k → t ≤ c.strength := by
  constructor
  · rintro ⟨n,h,le⟩
    obtain ⟨c,m,a,b,_⟩ := grade_attained _ _ _ _ h
    exact ⟨⟨c,m,a,b⟩,fun d u x y => Nat.le_trans le (grade_no_higher _ _ _ _ h d u x y)⟩
  · rintro ⟨⟨c,m,a,b⟩,hi⟩
    cases e : grade w k xs with
    | none =>
      exact (((grade_empty_iff w k xs).mp e c m).elim (fun h => h a) (fun h => h b)).elim
    | some n =>
      obtain ⟨d,u,x,y,eq⟩ := grade_attained _ _ _ _ e
      exact ⟨n,rfl,eq ▸ hi d u x y⟩

-- A project-specific predicate, conditional on the specified scoring
-- interpretation and on the admissibility of each supporting document.
def bonus (a b : Bool) := a || b
def gradeGate (a b : Nat) := teamGrade 1 7 [⟨1,1,7,some a⟩,⟨2,1,7,some b⟩]
theorem gradePair (a b : Nat) : gradeGate a b = some (min a b) := by
  simp [gradeGate,teamGrade,grade]
theorem swapped :
    gradeGate 1 3 = some 1 ∧ bonus false true = true ∧
    (false && true) = false ∧
    teamGrade 1 7 [⟨1,1,7,some 3⟩,⟨2,1,7,none⟩] = some 3 := by decide

-- A generic minimum-grade test cannot prove a complete roster. Supply
-- the external missing-holder policy separately, whenever applicable.
theorem hiddenMember (w k m g : Nat) (xs : List Share) (ok : teamGrade w k xs = some g) :
    teamGrade w k (⟨m,w,k,none⟩ :: xs) = some g :=
  (unqualified_invisible w k m xs).trans ok

-- Different holdings: the decisive documentary fact on the first two
-- allegations is rejection. A correction on the third does not by itself
-- change the result. The admitted effect is read from the authority.
def rejected : Contest.Evidence := { findings := some false }
theorem routed (p : Phase) (a : Alternatives) (loss : Bool) :
    dispose rejected .result p .none a loss = .reject ∧
    dispose cleared .result p .none a loss = .upheld .continueProcess ∧
    dispose {} .result p .none a loss = .awaitInvestigation := by
  exact ⟨rfl,rfl,rfl⟩

-- Exact inequalities only under the controlled assumptions of sole leader,
-- common score units, unchanged rivals, and no tie-break rule.
theorem correction (lead rival : Nat) :
    rival < lead - 4 ↔ rival + 4 < lead := by omega
theorem notArithmeticAlone :
    (90 : Nat) > 85 ∧ 90 - 4 > (85 : Nat) ∧
    (90 : Nat) > 87 ∧ 90 - 4 < (87 : Nat) := by decide
theorem scopeFork :
    let a := fun k : Bool => if k then (0 : Nat) else 7
    let b := fun k : Bool => if k then (4 : Nat) else 7
    U2147.Safe (fun _ => True) a b (fun k => k = true) ∧
    ∀ q : Bool → Prop, U2147.Safe (fun _ => True) a b q → q true := by
  dsimp only
  constructor
  · intro i miss
    cases i
    · exact ⟨trivial,rfl⟩
    · exact (miss rfl).elim
  · intro q s
    exact (U2147.least _ _ _ _).mp s true (by simp [U2147.Need])

-- One/either versus both: same two submitted records but different
-- objectives. On the mixed row, their least one-file proofs are disjoint.
def rows : List (Bool × Bool) :=
  [(false,false),(true,false),(false,true),(true,true)]
def both (x : Bool × Bool) := x.1 && x.2
def one (x : Bool × Bool) := bonus x.1 x.2
def joint (x : Bool × Bool) := (both x, one x)
def ask (x : Bool × Bool) (q : Bool) := if q then x.2 else x.1
def opt {A : Type} [DecidableEq A] (out : Bool × Bool → A) :=
  S4Menu.select ask out (fun _ => 1) [false,true] rows (S4Menu.atRow (false,true))

theorem localWitness :
    opt both = some [false] ∧ opt one = some [true] ∧ opt joint = some [false,true] := by
  decide

end S4GZ

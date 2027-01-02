import Ranked
import Components

/- These are controlled projections. The cases justify the questions,
   not the synthetic head counts, the costs or a complete factual roster. -/
namespace S4Proc
open RuleGauge RuleGauge.Contest S2Route
def cleared : Evidence := { findings := some true }
theorem entrance : clearFor cleared := by
  exact ⟨rfl,rfl,rfl⟩

-- TH. Veto for lot 2 removes one ID from candidacy, not from qualification.
-- Independent anchors make the count gate true. The supplier being replaced
-- is not one of the two residual alternatives.
def thInput (a : Bool) : S3Port.Input :=
  ⟨cleared,.result,.named,.possible,
   ⟨[1,2,3,4,5],3,1,[2,3].filter fun i => !(S3Examples.blocked true (if a then 2 else 3) i),[]⟩,
   false⟩
def thState (x y : Bool) (i : Nat) := if i=2 then x else if i=3 then y else true
def th (a x y : Bool) := S3Raw.recalc (thInput a) (thState x y)
def yes (a x y : Bool) := if a then y else x
def replaceFlag (d : Disposal) : Bool :=
  match d with
  | .upheld e => e.replaces
  | _ => false
theorem thFormula (a x y : Bool) :
    th a x y = .upheld (if yes a x y then .invalidateReplace else .invalidateRestart) := by
  cases a <;> cases x <;> cases y <;> decide
theorem thLocal (a x y : Bool) :
    replaceFlag (S3Port.run (thInput a) (thState x y)) = yes a x y := by
  rw [← S3Raw.full_equals_local]
  change replaceFlag (th a x y) = _
  rw [thFormula]
  cases yes a x y <;> rfl
theorem lotIdentity (a b : Bool) (i : Nat) :
    S3Examples.blocked true (if a then 2 else 3) i ≠
       S3Examples.blocked true (if b then 2 else 3) i ↔
       a ≠ b ∧ (i = 2 ∨ i = 3) := by
  rw [S3Examples.veto_delta]
  cases a <;> cases b <;> simp [eq_comm,or_comm]

-- WH. The relationship must itself be found externally. Do not equate
-- failing the contract gate with collusion or automatic individual removal.
def whInput : S3Port.Input :=
  ⟨cleared,.procedure,.signed,.established,⟨[1,2,3,4],3,1,[4],[]⟩,false⟩
def whState (x y : Bool) (i : Nat) := if i=1 then x else if i=2 then y else true
def wh (x y : Bool) := S3Raw.recalc whInput (whState x y)
theorem whFormula (x y : Bool) :
    wh x y = .upheld (if x || y then .rescindReplace else .rescindRestart) := by
  cases x <;> cases y <;> decide
theorem whEvidence (a b : Route.Supplier) (diff : a.id ≠ b.id) (eq : a.head = b.head) :
    Party.contractClear false [.single a,.single b] = false ∧
    wh false false = .upheld .rescindRestart ∧
    wh true true = .upheld .rescindReplace :=
  ⟨(S3Qual.same_responsible a b diff eq false).2,whFormula false false,whFormula true true⟩
theorem separatePremises (e : Evidence) (h : clearFor e)
    (a : Alternatives) (small : a.counted.length < a.threshold) :
    dispose e .procedure .signed .established a false = .upheld .rescindRestart :=
  S3Examples.shortfall _ _ _ _ _ h (.inl rfl) (by decide) small

-- JJ. Conditional first available ID in a stipulated order, not an actual
-- replacement order and not a mandate to replace.
def order (a : Bool) : List Nat := if a then [3,2] else [2,3]
def nominee (a x y : Bool) := S3Rank.pick (thState x y) (order a)
def firstID (a x y : Bool) := (nominee a x y).getD 0
theorem jjFormula (a x y : Bool) :
    (nominee a x y).isSome = (x || y) ∧
      firstID a x y = (if a then (if y then 3 else if x then 2 else 0)
          else (if x then 2 else if y then 3 else 0)) := by
  cases a <;> cases x <;> cases y <;> decide
theorem maskedRank :
    (nominee false true true).isSome = (nominee true true true).isSome ∧
      firstID false true true ≠ firstID true true true := by decide

-- FJ. A sustained issue, named and unsigned, no independent liability axis.
-- Count and qualified alternative are different evidence gates.
def fjState (i n b : Bool) : S3Docket.State :=
  ⟨.named,if i then .possible else .none,n,b,false⟩
def fjCode (e : Outcome) : Nat :=
  match e with
  | .continueProcess => 0
  | .invalidateRestart => 1
  | .invalidateReplace => 2
  | _ => 3
def fj (i n b : Bool) := S3Docket.pair (fjState i n b)
theorem fjFormula (i n b : Bool) :
    fjCode (fj i n b) = (if i then (if n && b then 2 else 1) else 0) ∧
    decide ((S3Docket.decode (fj i n b)).1 = .voidAward) = i := by
  cases i <;> cases n <;> cases b <;> decide
theorem actualFJ (i n b : Bool) (a : Alternatives)
    (c : n = a.meets) (alt : b = !a.pool.isEmpty) :
    dispose cleared .result .named (if i then .possible else .none) a false = .upheld (fj i n b) :=
  S3Docket.dispatch cleared .result (fjState i n b) a entrance (.inr rfl) ⟨c,alt⟩
theorem realizedFJ (i n b : Bool) :
    ∃ a : Alternatives, S3Docket.agreesWith (fjState i n b) a ∧
      dispose cleared .result .named (if i then .possible else .none) a false = .upheld (fj i n b) :=
  S3Docket.reachable (fjState i n b) cleared entrance .result (.inr rfl)

theorem coherentNotFree :
    ∃ a : Alternatives, a.meets = false ∧ !a.pool.isEmpty = true ∧
      dispose cleared .result .named .possible a false = .upheld .invalidateRestart := by
  exact ⟨S2Route.few,by decide⟩

-- Conditions are essential: the same roster cannot justify replacing
-- a missing factual finding with the default positive precondition.
theorem entranceControl (a : Alternatives) :
    dispose {} .result .named .possible a false = .awaitInvestigation ∧
    dispose cleared .documents .named .possible a false = .upheld .invalidateRestart := by
  exact ⟨rfl,rfl⟩

end S4Proc

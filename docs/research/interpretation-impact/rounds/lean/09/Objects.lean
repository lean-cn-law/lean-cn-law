namespace Scope
open CnLaw.Semantics.LaborNoncompete

theorem noClaim (c : Clause) (excess : Bool) :
    support c ⟨false,false⟩ excess = .noConclusion := by
  unfold support
  split <;> rfl
theorem noChangeFromDurationAlone (c : Clause) (t : Nat) (r : Requests) (fixed : Bool) :
    support {c with months := t} r fixed = support c r fixed := rfl
theorem noUniversalSkip (c : Clause) (h : c.exposed = true) :
    support c ⟨false,true⟩ true ≠ support c ⟨false,true⟩ false := by
  simp [support,h]
theorem exposure (c : Clause) (excess : Bool) :
    support c ⟨true,false⟩ excess = .nonEffect ↔ c.exposed = false := by
  cases h : c.exposed <;> simp [support,h]
end Scope

namespace Object
open CnLaw.AdministrativeJudgment
def verdict (ground : Option Ground) (harm : Bool) :=
  judge .annul none ⟨none,ground,harm⟩

theorem keepReasons (g k : Ground) (harm : Bool) :
    verdict (some g) harm = verdict (some k) harm := rfl
theorem ordinaryCases (g : Ground) :
    verdict (some g) false = .annulInWholeOrPart ∧
    verdict (some g) true = .unlawfulWithoutAnnulment ∧
    verdict none false = .outsideArticle70 := by exact ⟨rfl,rfl,rfl⟩

-- A closed vocabulary for the four observations here. No other appellate
-- outcomes are coerced into these alternatives.
inductive First where | annulAct | rejectSuit deriving Repr, DecidableEq
inductive Second where | affirm | setAsideAndReject deriving Repr, DecidableEq
def effect (first : First) : Second → First
  | .affirm => first
  | .setAsideAndReject => .rejectSuit

def firstToken : First → Bool
  | .annulAct => true
  | .rejectSuit => false
def secondToken : Second → Bool
  | .affirm => false
  | .setAsideAndReject => true

theorem material (a : First) (b : Second) :
    a ≠ effect a b ↔ a = .annulAct ∧ b = .setAsideAndReject := by
  cases a <;> cases b <;> decide
theorem twinErrors :
    (firstToken .annulAct = secondToken .setAsideAndReject ∧
      First.annulAct ≠ effect .annulAct .setAsideAndReject) ∧
    (firstToken .annulAct ≠ secondToken .affirm ∧
      First.annulAct = effect .annulAct .affirm) := by decide
theorem objectLost :
    ¬∃ f : Bool → First, f (firstToken .annulAct) = .annulAct ∧
      f (secondToken .setAsideAndReject) = effect .annulAct .setAsideAndReject := by
  rintro ⟨f,h,k⟩
  have wrong : First.annulAct = .rejectSuit := h.symm.trans k
  contradiction

-- A model giving only two possible grounds, one optional slot per computation.
-- Project the same accepted evidence twice; preserve its identity in the audit.
def sameDecision (x : Bool) :=
  if x then verdict (some .insufficientEvidence) false else verdict (some .legalError) false
theorem cannotRecoverGround :
    ¬∃ decode : Result → Bool, ∀ b, decode (sameDecision b) = b := by
  rintro ⟨d,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))
end Object

namespace Evidence9
-- Reusing final judgments, reasons, and the sources of those reasons are
-- three different questions even if the answer to the first is certain.
structure View where
  answer : Bool
  ground : Bool
  source : Bool
def old : View := ⟨true,true,true⟩
def revised (b : Bool) : View := ⟨true,b,!b⟩
theorem oneWorldRequired :
    (∀ x, old.answer = (revised x).answer) ∧
    (∃ x, old.ground = (revised x).ground) ∧
    (∃ x, old.source = (revised x).source) ∧
    ¬∃ x, old.ground = (revised x).ground ∧ old.source = (revised x).source := by decide

variable {X Y : Type}
-- If several jointly feasible relations are admitted but the extremes are
-- not, equality of bound images is still sufficient, not always necessary.
theorem restricted {K : (X → Prop) → Prop} (f : X → Y) (l h : X → Prop)
    (bounds : ∀ r, K r → Bracket.between l h r)
    (done : Bracket.exact f l h) :
    ∀ r s, K r → K s → ∀ y, Bracket.seen f r y ↔ Bracket.seen f s y := by
  intro r s hr hs
  have le : Bracket.sub l h := fun x e => (bounds r hr).2 _ ((bounds r hr).1 x e)
  exact (Bracket.allCompletions f _ _ le).mp done _ _ (bounds r hr) (bounds s hs)

theorem strictOverestimate :
    let k : (Bool → Prop) → Prop := fun r => ∃ x, r x
    let f : Bool → Bool := fun _ => true
    (∀ r s, k r → k s → ∀ y, Bracket.seen f r y ↔ Bracket.seen f s y) ∧
    ¬Bracket.exact f (fun _ => False) (fun _ => True) := by
  constructor
  · rintro r s ⟨x,hx⟩ ⟨z,hz⟩ y
    constructor
    · rintro ⟨_,_,e⟩
      exact ⟨z,hz,e⟩
    · rintro ⟨_,_,e⟩
      exact ⟨x,hx,e⟩
  · intro h
    obtain ⟨_,bad,_⟩ := h true ⟨true,trivial,rfl⟩
    exact bad

-- Comparison of projections on the same joint facts.
theorem criterion {V : Type} [DecidableEq V] (l h : X → Prop) (ok : Bracket.sub l h)
    (a b : X → V) :
    (∀ r, Bracket.between l h r → Bracket.reuse r a b id id) ↔
      (∃ x, l x) ∧ ∀ x, h x → a x = b x := by
  simpa only [Bracket.certain,Bracket.reuse,id_eq,decide_eq_true_eq] using
    (Bracket.certificate (fun x => decide (a x = b x)) l h ok true)
end Evidence9

#print axioms Scope.noClaim
#print axioms Scope.noChangeFromDurationAlone
#print axioms Scope.noUniversalSkip
#print axioms Scope.exposure
#print axioms Object.keepReasons
#print axioms Object.ordinaryCases
#print axioms Object.material
#print axioms Object.twinErrors
#print axioms Object.objectLost
#print axioms Object.cannotRecoverGround
#print axioms Evidence9.oneWorldRequired
#print axioms Evidence9.restricted
#print axioms Evidence9.strictOverestimate
#print axioms Evidence9.criterion

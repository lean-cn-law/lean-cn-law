import Route
import Transport

/- These are *local* article ports. No choice of governing law or transition
   rule is inferred. The same abstract procurement facts can be sent to two
   formal texts for comparison; their effective times are not simultaneous. -/
namespace S2Version
open RuleGauge RuleGauge.Contest S2Route

inductive First where
  | illegalScope | voidAward | rescind
  deriving DecidableEq, Repr
inductive Next where
  | restart | replace
  deriving DecidableEq, Repr

-- A partial decoder: outputs outside this question are not silently
-- classified as 'no replacement'. In particular there is no default for hold.
def decode : Disposal → Option (First × Next)
  | .upheld .invalidateRestart => some (.voidAward,.restart)
  | .upheld .invalidateReplace => some (.voidAward,.replace)
  | .upheld .rescindRestart => some (.rescind,.restart)
  | .upheld .rescindReplace => some (.rescind,.replace)
  | _ => none

def first94 : Stage → First
  | .awarded => .voidAward
  | .contracted => .rescind

def next94 (b : Bool) : Next := if b then .replace else .restart

-- MOF 20, art 19 (1),(2) only. Unknown scope of total/partial illegality
-- remains coarsened. This is intentionally not an upstream rule.
def at19 : Stage → First × Next
  | .awarded => (.illegalScope,.restart)
  | .contracted => (.rescind,.restart)

def at94 (s : Docket) (p : Stage) (a : Alternatives) : First × Next :=
  (first94 p,next94 (optionOf s a))

theorem decoded (e : Evidence) (s : Docket) (p : Stage) (i : Impact)
    (a : Alternatives) (loss : Bool) (ok : clearFor e) (hi : i ≠ .none) :
    decode (dispose e (asSubject s) (asPhase p) i a loss) = some (at94 s p a) := by
  rw [actual e s p i a loss ok hi]
  unfold at94
  cases p <;> cases optionOf s a <;> rfl

theorem decoder_exact (x : Disposal) :
    decode x ≠ none ↔ ∃ p b, x = .upheld (effect p b) := by
  constructor
  · intro h
    cases x with
    | upheld o =>
      cases o <;> try contradiction
      · exact ⟨.awarded,false,rfl⟩
      · exact ⟨.awarded,true,rfl⟩
      · exact ⟨.contracted,false,rfl⟩
      · exact ⟨.contracted,true,rfl⟩
    | _ => contradiction
  · rintro ⟨p,b,rfl⟩
    cases p <;> cases b <;> simp [effect,decode]

def keepNext (s : Docket) (a : Alternatives) :=
  s = .file ∨ ¬ countOK a ∨ ¬ poolOK a

theorem restart_iff (s : Docket) (a : Alternatives) :
    optionOf s a = false ↔ keepNext s a := by
  have neg : a.replace = false ↔ ¬ countOK a ∨ ¬ poolOK a := by
    classical
    have pos := eligible a
    constructor
    · intro no
      by_cases ok : countOK a
      · exact .inr (fun p => Bool.noConfusion (no.symm.trans (pos.mpr ⟨ok,p⟩)))
      · exact .inl ok
    · intro h
      cases c : a.replace
      · rfl
      · exact (h.elim (fun n => n (pos.mp c).1) (fun n => n (pos.mp c).2)).elim
  cases s <;> simp [optionOf,flexible,keepNext,neg]

theorem next_iff (s : Docket) (p : Stage) (a : Alternatives) :
    (at19 p).2 = (at94 s p a).2 ↔ keepNext s a := by
  rw [← restart_iff]
  unfold at94
  cases p <;> cases optionOf s a <;> decide

theorem direct_iff (s : Docket) (p : Stage) (a : Alternatives) :
    (at19 p).1 = (at94 s p a).1 ↔ p = .contracted := by
  cases p <;> simp [at19,at94,first94]

theorem pair_iff (s : Docket) (p : Stage) (a : Alternatives) :
    at19 p = at94 s p a ↔ p = .contracted ∧ keepNext s a := by
  rw [Prod.ext_iff, direct_iff, next_iff]

-- An actual witness of the old text's trigger is required before speaking
-- of an old disposition. The alternative unlawful-generation trigger need
-- not imply the impact requirement of the other port.
structure Legacy where
  fileOrProcedureImpact : Prop
  unlawfulGeneration : Prop

def triggered (x : Legacy) := x.fileOrProcedureImpact ∨ x.unlawfulGeneration
def oldRecord (x : Legacy) (p : Stage) (v : First × Next) :=
  triggered x ∧ v = at19 p

theorem cross_iff (x : Legacy) (e : Evidence) (s : Docket) (p : Stage)
    (i : Impact) (a : Alternatives) (loss : Bool)
    (ok : clearFor e) (hi : i ≠ .none) :
    (∃ v, oldRecord x p v ∧
       decode (dispose e (asSubject s) (asPhase p) i a loss) = some v) ↔
      triggered x ∧ p = .contracted ∧ keepNext s a := by
  rw [decoded e s p i a loss ok hi]
  constructor
  · rintro ⟨v,⟨old,rfl⟩,eq⟩
    exact ⟨old,(pair_iff ..).mp (Option.some.inj eq.symm)⟩
  · rintro ⟨old,h⟩
    exact ⟨_,⟨old,rfl⟩,congrArg some ((pair_iff ..).mpr h).symm⟩

-- For a partial record W, all completions must be in the admitted domain.
-- A coarse question and an ordered pair have different release conditions.
def survives {W A : Type} (D : W → Prop) (f g : W → A) :=
  (∃ w, D w) ∧ ∀ w, D w → f w = g w

theorem partial_pair {W : Type} (D : W → Prop) (s : W → Docket)
    (p : W → Stage) (a : W → Alternatives) :
    survives D (fun w => at19 (p w)) (fun w => at94 (s w) (p w) (a w)) ↔
    (∃ w, D w) ∧ ∀ w, D w → p w = .contracted ∧ keepNext (s w) (a w) := by
  simp only [survives,pair_iff]

theorem partial_next {W : Type} (D : W → Prop) (s : W → Docket)
    (p : W → Stage) (a : W → Alternatives) :
    survives D (fun w => (at19 (p w)).2) (fun w => (at94 (s w) (p w) (a w)).2) ↔
    (∃ w, D w) ∧ ∀ w, D w → keepNext (s w) (a w) := by
  simp only [survives,next_iff]

-- Even when the old and new projected values are equal, an old legal
-- reference is not a new one. The tags denote citations, not text identity.
inductive Basis where
  | old19 | new31 | new32
  deriving DecidableEq
def basis94 : Docket → Basis
  | .file => .new31
  | _ => .new32

theorem citation_differs (s : Docket) (p : Stage) (a : Alternatives) :
    (Basis.old19, at19 p) ≠ (basis94 s,at94 s p a) := by
  intro h
  have bad := congrArg Prod.fst h
  cases s <;> cases bad

-- The old and new texts are never simultaneously active by this calendar.
-- Input numbers must already be valid, ordered YYYYMMDD dates; this is
-- not a choice-of-law theorem and does not settle transitional matters.
def active20 (d : Nat) := 20040911 ≤ d ∧ d < 20180301
def from94 (d : Nat) := 20180301 ≤ d
theorem disjoint (d : Nat) : ¬ (active20 d ∧ from94 d) :=
  fun h => Nat.not_lt_of_ge h.2 h.1.2

theorem boundary : active20 20180228 ∧ ¬ active20 20180301 ∧
    ¬ from94 20180228 ∧ from94 20180301 := by
  unfold active20 from94; decide

-- A coarse re-procurement decision can survive when the first measure cannot.
theorem cannot_upgrade :
    (at19 .awarded).2 = (at94 .file .awarded can).2 ∧
    at19 .awarded ≠ at94 .file .awarded can ∧
    at19 .contracted = at94 .file .contracted can ∧
    at19 .contracted ≠ at94 .process .contracted can := by
  decide
end S2Version

import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Kernel.Temporal.Query

namespace CnLaw.Syntax.Static
open CnLaw.LegalModel

variable {E F T A : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- Walk strictly down the selected tree. A clause cannot acquire the
interpretation of an identically spelled sibling, or override its source. -/
def Cursor.readingAnchor (c : Cursor s) : Except Failure (Cursor s) := do
  let mut current := c
  for _ in [:c.id - c.node.start + 1] do
    let refs := current.node.row.grammar.references
    let parents := refs.filterMap fun link => match link with
      | .inherited name => some name
      | _ => none
    let localChoices := refs.filterMap fun link => match link with
      | .alternatives choices => some choices
      | _ => none
    match parents, localChoices with
    | [], [choices] =>
      unless choices.valid do throw .conflict
      return current
    | [name], [] =>
      let hit ← query s name
      if hit.id < current.node.start || hit.id >= current.id then throw .wrongSource
      current := hit.cursor
    | [], [] => throw .missingField
    | _, _ => throw .conflict
  throw .invalidTree

/-- The proofs are independent of the article syntax. They may be
instantiated for any factual domain and reused at a verified occurrence. -/
structure Comparisons (roster : Readings) (F T A : Type) where
  valid : roster.valid = true
  candidates : Array (NodeCompetition.Candidate F T A)
  exactKeys : (candidates.map (·.key)).toList = roster.keys
  certificates : Array (NodeCompetition.Certificate candidates)
  complete : ∀ i j : Fin candidates.size, i < j →
    (i.val,j.val) ∈ (NodeCompetition.coverage candidates certificates).certified.toList

/-- A comparison bundle applies to an occurrence only when the ordered
roster and its preferred reading agree exactly. -/
structure Competition (c : Cursor s) (F T A : Type) where
  roster : Readings
  declared : c.node.row.grammar.references.filterMap
    (fun link => match link with | .alternatives r => some r | _ => none) = [roster]
  proof : Comparisons roster F T A

def Competition.choose {c : Cursor s} (contest : Competition c F T A)
    (requested : Option Lean.Name) : Except Failure (NodeCompetition.Candidate F T A) := do
  let some key := requested.orElse (fun _ => contest.roster.preferred) | throw .conflict
  let some candidate := contest.proof.candidates.find? (·.key == key) | throw .missingField
  return candidate

def Comparisons.bind {roster : Readings} (bundle : Comparisons roster F T A)
    (origin : Cursor s) : Except Failure (Competition origin F T A) := do
  if h : origin.node.row.grammar.references.filterMap
      (fun link => match link with | .alternatives r => some r | _ => none) = [roster] then
    return ⟨roster,h,bundle⟩
  else throw .wrongSource

/-- Use the actual interpretation, including its required context, for
both the comparison and arbitrary later facts. -/
def classificationCandidate {Concept Identity Subject Property : Type}
    {Criterion : ConceptReading → Type} (key : Lean.Name)
    (window : TemporalValidity.ProvisionWindow)
    (interpretation : DatedInterpretation
      (fun t => ObjectClassificationQuery t Concept Identity Subject Property Criterion)) :
    NodeCompetition.Candidate
      (ObjectClassificationQuery T Concept Identity Subject Property Criterion) T Bool :=
  ⟨key, fun q t =>
      match interpretation.requiredContext with
      | none => window.inForceAt q.clock t
      | some ctx => window.inForceAt q.clock t ∧ ctx.window.inForceAt q.clock t,
    fun q t answer => interpretation.judgesObjectAt {q with instant := t} answer,
    fun q t _ _ h g => interpretation.judgesObjectAt_unique {q with instant := t} h g⟩

section
variable {Concept Identity Subject Property : Type} {Criterion : ConceptReading → Type}
    [DecidableEq Identity] [DecidableEq Subject] [DecidableEq Property]
    (q : ObjectClassificationQuery T Concept Identity Subject Property Criterion)

theorem recordedRole_exact (window : TemporalValidity.ProvisionWindow)
    (reading : DatedInterpretation
      (fun t => ObjectClassificationQuery t Concept Identity Subject Property Criterion))
    (subject : Subject) (role : Property)
    (records : CnLaw.LegalModel.Facts T (Identity × Subject) Property Bool) (answer : Bool)
    (h : q.agreesWithRecordedRoleAt window reading subject role records answer) :
    CnLaw.LegalModel.Facts.uniqueVerifiedValueAt records q.classification.sourceValid
      (q.object, subject) role q.instant = some answer :=
  h.2.2

theorem designation_requires_effect (effective : Prop) (subject : Subject) (role : Property)
    (qualifies : Identity → Prop) (answer : Bool) (inactive : ¬ effective) :
    ¬ q.judgesDesignationAt effective subject role qualifies answer :=
  fun h => inactive h.1

end
end CnLaw.Syntax.Static

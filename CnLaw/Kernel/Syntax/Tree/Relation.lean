import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Entity.RelationEvidence

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- A relative clause sets a standard for the object of performance.
The obligation to act does not depend on already meeting that standard. -/
structure ObjectStandard (s : Selected db key) where
  private mk ::
  subject : ObjectId
  relation : ObjectId
  reference : ObjectId
  orientation : CnLaw.Syntax.RelationClaims.Orientation
  predicate : Cursor s
  complement : Cursor s

def Cursor.objectStandard [DecidableEq E] (object : Cursor s) : Except Failure (ObjectStandard s) := do
  let some acl ← object.nominalModifier .acl | throw .missingEvidence
  let label := acl.node.row.grammar
  unless label.category == .lex .VERB && label.adjunction do throw .wrongSource
  let some parts := acl.children | throw .invalidTree
  let [verb] := parts.filter (fun p => p.node.row.grammar.category == .lex .VERB &&
    p.node.row.grammar.dependency.isNone && !p.node.row.grammar.adjunction) | throw .wrongSource
  unless verb.node.children.isEmpty do throw .wrongSource
  let some phrase := acl.role .obl | throw .missingEvidence
  let some (_,other) := phrase.adposition .obl | throw .wrongSource
  let markers := parts.filterMap fun p => do
    let .orientation o ← p.binding.bind (·.meaning) | none
    return (p,o)
  let [(marker,direction)] := markers | throw .missingEvidence
  unless marker.node.row.grammar.category == .lex .ADV &&
      !parts.any (fun c => [some UD.DepRel.obj,some .nsubj,some .ccomp].contains
        c.node.row.grammar.dependency) do throw .wrongSource
  return ⟨← (← object.nominalHead).objectId,← verb.objectId,← (← other.nominalHead).objectId,
    direction,verb,other⟩

/-- Pool both directions *before* checking agreement. An affirmative
reverse observation must not mask conflicting direct observations. -/
def ObjectStandard.assessAt (r : ObjectStandard s)
    (evidence : CnLaw.Syntax.RelationClaims.EvidenceAt T) : FactStatus :=
  let roles := fun (a b : ObjectId) => [((⟨"role.subject"⟩ : ObjectId),a),(⟨"role.reference"⟩,b)]
  let direct := roles r.subject r.reference
  let reverse := roles r.reference r.subject
  let relevant := evidence.records.filter fun row =>
    row.matchesRoles direct || (r.orientation == .symmetric && row.matchesRoles reverse)
  (({evidence with records := relevant}.answer r.relation []).map FactStatus.ofBool).getD .undetermined

end CnLaw.Syntax.Static

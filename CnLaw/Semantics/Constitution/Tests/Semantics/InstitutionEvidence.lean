-- @audit-support
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Entity.RelationEvidence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

namespace CnLaw.Semantics.Constitution.Tests.InstitutionEvidence
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static

variable {db : Registry Edition} {k : ProvisionId} {s : Selected db k}

def loc (source : Selected db k) (name : Lean.Name) : Option (Cursor source) := do
  return (← (query source name).toOption).cursor

def atomAt (c : Cursor s) : Option SourcePayloadBinding := do
  let h ← c.nominalHead.toOption
  let terms := h.node.row.grammar.references.filterMap fun link =>
    match link with | .exported term => some term | _ => none
  match terms with
  | [] => h.binding
  | [term] =>
    let origin ← (h.resolve term).toOption
    let target ← origin.origin.binding
    if let some localValue := h.binding then
      guard (localValue.identity == target.identity && localValue.referent == target.referent)
    return target
  | _ => none

def refAt (c : Cursor s) : Option ObjectRef := do
  (← c.nominalHead.toOption).objectReference.toOption

-- This is the explicit system used by the administrative-division examples,
-- not a general or default classification system in the kernel.
def administrativeDivisionSystem : ObjectId := ⟨"cn.classification.administrative-division"⟩

def categoryAt (system : ObjectId) (c : Cursor s) : Option ObjectId := do
  (← c.nominalHead.toOption).categoryKeyFor system |>.toOption

def idAt (c : Cursor s) : Option ObjectId := do
  let .object id ← refAt c | none
  return id

def pieces (c : Cursor s) := (c.projectedGroup.map (·.members)).getD [c]

def qualifier (c : Cursor s) (r : UD.DepRel) : Option (Cursor s) :=
  (c.nominalModifier r).toOption.join

def several (c : Cursor s) : Bool :=
  c.indefiniteMeasure.toOption.join.any fun m => m.cardinality == .unspecified && m.measure == .count && m.number.id != m.unit.id

def stated (source : Selected db k) : LegalModel.ConceptReading :=
  { source := source.record.site.source, methods := [.literal],
    conclusion := "按所选原文核对机关关系。", scopeNote := "不推定具体机关或行为存在。" }

def changedLabel (c : Cursor s) (alter : Label → Label)
    (check : {db' : Registry Edition} → Selected db' k → Option Bool) : Option Bool := do
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == c.id then {row with grammar := alter row.grammar} else row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
  let alt (id : ProvisionId) (e : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == k && e == s.edition then .ok ⟨s.record.site,tree⟩ else db.record id e
  let edited : Registry Edition := { db with record := alt }
  let selected ← (edited.atEdition k s.edition).toOption
  return check selected != some true

end CnLaw.Semantics.Constitution.Tests.InstitutionEvidence

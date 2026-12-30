import CnLaw.Kernel.Syntax.Tree.Qualification

/-! A selected purpose and its independently observed instruments. -/
namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization
variable {E T : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- The instruments and goal are different evidence questions. A positive
observation of either cannot answer the other, even at the same event. -/
structure PurposeObservations (T : Type) where
  private mk ::
  issuer : ObjectId
  instruments : List (ObjectId × FactKey T)
  goal : FactKey T

def PurposeFrame.observationDemands [DecidableEq E] (p : PurposeFrame s) (event : T) :
    Except Failure (PurposeObservations T) := do
  let (issuer,issuerQualifications) ← p.issuer.qualifiedConditionObject
  let governors ← p.governors.mapM Cursor.predicateOccurrence
  let some matrix := p.clause.parent? | throw .invalidTree
  let some root := matrix.parent? | throw .invalidTree
  let some parts := root.children | throw .invalidTree
  unless root.node.row.grammar.category == .S && parts.any (·.id == matrix.id) &&
      parts.any (·.id == p.issuer.id) do throw .wrongSource
  let [scope] := parts.filter (fun part => part.node.row.grammar.adjunction &&
    part.node.row.grammar.dependency == some .obl) | throw .missingField
  -- This is a single matrix with a local outer instrument. A sibling
  -- independent predicate or extra unresolved attachment cannot borrow it.
  unless parts.all (fun child =>
    child.id == p.issuer.id || child.id == matrix.id || child.id == scope.id ||
      (child.node.children.isEmpty && child.node.row.grammar.category == .lex .PUNCT))
    do throw .wrongSource
  let some (marker,body) := scope.adposition .obl | throw .wrongSource
  unless marker.binding.bind (·.meaning) == some (.participantRole .instrument) do throw .wrongSource
  let some group := body.projectedGroup | throw .missingEvidence
  unless group.modifiers.isEmpty do throw .missingEvidence
  let instruments : List (ObjectId × FactKey T) ← group.members.mapM fun member => do
    let (instrument,qualifications) ← member.qualifiedConditionObject
    return (instrument.identity,⟨s.record.site,member.id,event,.purposeInstrument {
      issuer,issuerQualifications,governors,scope := scope.id,marker := marker.id,instrument,qualifications}⟩)
  let (goal,subjectQualifications,objectQualifications) ← p.content.qualifiedSourceOccurrence
  let modifiers : List (List SourceQualificationOccurrence) ← p.content.modifiers.mapM fun modifier => do
    let g := modifier.node.row.grammar
    unless g.adjunction && g.dependency == some .advmod do throw .wrongSource
    let some (_,body) := modifier.adposition .obl | throw .missingEvidence
    let (member,qualifications) ← body.qualifiedConditionObject
    return (⟨goal.predicate.occurrence,modifier.id,.advmod,member,none⟩ : SourceQualificationOccurrence) :: qualifications
  let some host := p.content.predicate.parent? | throw .wrongSource
  let some children := host.children | throw .invalidTree
  let manners ← (children.filter fun child => child.node.row.grammar.dependency == some .advmod &&
    !child.node.row.grammar.adjunction).mapM fun child => do
      unless child.node.children.isEmpty && child.node.row.grammar.category == .lex .ADV do throw .wrongSource
      let member ← child.objectOccurrence
      return (⟨goal.predicate.occurrence,child.id,.advmod,member,none⟩ : SourceQualificationOccurrence)
  return ⟨issuer.identity,instruments,⟨s.record.site,p.clause.id,event,.purposeGoal {
    issuer,issuerQualifications,governors,goal,subjectQualifications,objectQualifications,
    modifiers := modifiers.flatten ++ manners}⟩⟩

/-- Preserve raw evidence even when a particular actor or legal scope
does not apply. Neither observing a means nor observing its goal establishes
the other, and this report is not a normative conclusion. -/
def PurposeObservations.report [DecidableEq T] (p : PurposeObservations T)
    (actor : ObjectId) (force : FactStatus) (facts : Observations T) :
    List (ObjectId × ParticipationReport) × ParticipationReport :=
  let scope := force.and (.ofBool (p.issuer == actor))
  (p.instruments.map fun (member,key) => (member,⟨scope,key.read facts⟩),
    ⟨scope,p.goal.read facts⟩)

/-- The scoped result keeps the former evaluation contract. Use report
for independent observations irrespective of the supplied legal scope. -/
def PurposeObservations.evaluate [DecidableEq T] (p : PurposeObservations T)
    (actor : ObjectId) (force : FactStatus) (facts : Observations T) :
    List (ObjectId × FactStatus) × FactStatus :=
  let (instruments,goal) := p.report actor force facts
  (instruments.map fun (member,report) => (member,report.applicability.and report.observed),
    goal.applicability.and goal.observed)

end CnLaw.Syntax.Static

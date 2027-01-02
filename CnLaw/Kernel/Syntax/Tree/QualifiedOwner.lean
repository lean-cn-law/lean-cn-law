import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Entity.RelationEvidence

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E T : Type} [DecidableEq E] {db : Registry E} {k : ProvisionId} {s : Selected db k}

/-- An exact typed member retains its source occurrence and all existing
nominal/relative qualifications. The query does not establish that a
particular real person/institution belongs to a class or qualifies. -/
structure QualifiedDirectedSource (s : Selected db k) where
  private mk ::
  source : DirectedSource s
  actor : PreparedNominalMember s ObjectRef
  recipients : List (PreparedNominalMember s ObjectRef)
  target : Option (PreparedNominalMember s ObjectRef)

def DirectedSource.qualified [DecidableEq E] (source : DirectedSource s) :
    Except Failure (QualifiedDirectedSource s) := do
  let [actor] ← source.subject.nominalGroupReferenceQualifications | throw .conflict
  unless actor.head.identity != .unidentified do throw .missingEvidence
  let recipients ← source.recipients.nominalGroupReferenceQualifications
  unless !recipients.isEmpty &&
      (recipients.map (·.head.occurrence)).Nodup &&
      recipients.all (fun member => member.head.identity != .unidentified) do throw .conflict
  let target ← source.target.mapM fun node => do
    unless node.node.row.grammar.dependency == some .obj do throw .wrongSource
    let [one] ← node.nominalGroupReferenceQualifications | throw .conflict
    unless one.head.identity != .unidentified do throw .missingEvidence
    return one
  return ⟨source,actor,recipients,target⟩

/-- The actual local relation of the issuer to the superior is a nominal
qualification or a relative verb, never inferred from its category. -/
structure SourceOwnerRelation where
  issuer : SourceObjectOccurrence ObjectRef
  relation : SourceObjectOccurrence
  attachment : Nat
  role : UD.DepRel

structure QualifiedOwnerAction (s : Selected db k) where
  private mk ::
  predicate : Cursor s
  modality : Option NKind
  actor : SourceObjectOccurrence ObjectRef
  rank : SourceObjectOccurrence
  rankRelation : SourceObjectOccurrence
  object : SourceObjectOccurrence ObjectRef
  owners : List SourceOwnerRelation
  qualification : Option SourceObjectOccurrence

private def SourceObjectOccurrence.exactObject (source : SourceObjectOccurrence ObjectRef) :
    Except Failure SourceObjectOccurrence := do
  let .object id := source.identity | throw .wrongSource
  return ⟨source.occurrence,id⟩

/-- Reuse the selected nominal/relative projection once. A rank qualifier,
an owner relation, and the legal object qualifier are different edges of
the same source, not category facts inferred from one another. -/
def Cursor.qualifiedOwnerAction (verb : Cursor s) :
    Except Failure (QualifiedOwnerAction s) := do
  let p ← verb.predicateContentFor none
  let some subject := p.subject | throw .missingField
  let some object := p.object | throw .missingField
  unless p.distributed.isEmpty && p.obliques.isEmpty do throw .wrongSource
  let [actor] ← subject.nominalGroupReferenceQualifications | throw .conflict
  let [target] ← object.nominalGroupReferenceQualifications | throw .conflict
  let [rank,rankRelation] := actor.qualifiers.nominal | throw .missingEvidence
  unless actor.qualifiers.relative.isEmpty && rank.governor == actor.head.occurrence &&
      rank.relation == .nmod && rankRelation.governor == rank.member.occurrence &&
      rankRelation.relation == .nmod &&
      rank.referring.isNone && rankRelation.referring.isNone do throw .wrongSource
  let rankId ← rank.member.exactObject
  let rankOperator ← rankRelation.member.exactObject
  let direct := target.qualifiers.nominal.filter (·.governor == target.head.occurrence)
  let (owners,qualifiers) := direct.partition (·.relation == .nmod)
  unless !owners.isEmpty && owners.all (·.referring.isNone) do throw .missingEvidence
  let qualifier ← match qualifiers with
    | [] => pure none
    | [q] => do
      unless q.relation == .amod && q.referring.isNone do throw .wrongSource
      some <$> q.member.exactObject
    | _ => throw .conflict
  let links ← owners.mapM fun owner => do
    let nested := target.qualifiers.nominal.filter (·.governor == owner.member.occurrence)
    let embedded := target.qualifiers.relative.filter (·.governor.occurrence == owner.member.occurrence)
    match nested,embedded with
    | [link],[] =>
      unless link.relation == .nmod && link.referring.isNone do throw .wrongSource
      return ⟨owner.member,← link.member.exactObject,link.attachment,.nmod⟩
    | [],[link] =>
      let frame := link.frame
      unless frame.subject.isNone && frame.object.isNone &&
          frame.modifiers.isEmpty && frame.obliques.isEmpty do throw .wrongSource
      return ⟨owner.member,← frame.predicate.objectOccurrence,link.attachment.id,.acl⟩
    | _,_ => throw .conflict
  unless target.qualifiers.nominal.all (fun edge =>
      edge.governor == target.head.occurrence ||
      owners.any (fun owner => edge.governor == owner.member.occurrence)) &&
    target.qualifiers.relative.all (fun edge =>
      owners.any (fun owner => edge.governor.occurrence == owner.member.occurrence)) &&
    (links.map (fun link => (link.issuer.identity,link.relation.identity))).Nodup do throw .conflict
  return ⟨verb,p.modal.bind Cursor.modality,actor.head,rankId,rankOperator,target.head,links,qualifier⟩

-- Role identifiers describe the caller's dated fact schema, not new
-- author-defined legal models or additional readings of the source.
structure OwnerEvidenceRoles where
  actor : ObjectId
  actorSystem : ObjectId
  actorKind : ObjectId
  rank : ObjectId
  superior : ObjectId
  issuer : ObjectId
  issuerSystem : ObjectId
  issuerKind : ObjectId
  document : ObjectId
  objectKind : ObjectId

structure QualifiedOwnerFacts where
  actor : ObjectId
  issuer : ObjectId
  issuerClass : ObjectRef
  document : ObjectId
  instrument : ObjectId
  relation : ObjectId
  roles : OwnerEvidenceRoles

structure QualifiedOwnerReport where
  actorClassification : Option Bool
  issuerClassification : Option Bool
  rank : Option Bool
  relation : Option Bool
  qualification : Option Bool
  deriving BEq

def QualifiedOwnerReport.applicable (r : QualifiedOwnerReport) : FactStatus :=
  FactStatus.all ([r.actorClassification,r.issuerClassification,r.rank,r.relation,r.qualification].map fun answer =>
    (answer.map FactStatus.ofBool).getD .undetermined)

private def readDistinct (evidence : RelationClaims.EvidenceAt T) (key : ObjectId)
    (roles : List (ObjectId × ObjectId)) : Option Bool := do
  guard ((roles.map Prod.fst).Nodup)
  evidence.answer key roles

/-- Every observation belongs to a selected actual actor, issuer category,
relation and legal object. Missing rank or classification does not
erase an independent relation/defect observation, nor establish authority. -/
def QualifiedOwnerAction.observe (p : QualifiedOwnerAction s) (facts : QualifiedOwnerFacts)
    (evidence : RelationClaims.EvidenceAt T) : Option QualifiedOwnerReport := do
  let .category actorSystem actorKind := p.actor.identity | none
  let .object instrument := p.object.identity | none
  let [owner] := p.owners.filter (fun r => r.issuer.identity == facts.issuerClass &&
    r.relation.identity == facts.relation) | none
  let .category ownerSystem ownerKind := owner.issuer.identity | none
  guard (instrument == facts.instrument)
  let roles := facts.roles
  let rank := readDistinct evidence p.rankRelation.identity
    [(roles.actorSystem,actorSystem),(roles.actorKind,actorKind),
      (roles.rank,p.rank.identity),(roles.actor,facts.actor)]
  let relation := readDistinct evidence owner.relation.identity
    [(roles.issuerSystem,ownerSystem),(roles.issuerKind,ownerKind),
      (roles.superior,facts.actor),(roles.issuer,facts.issuer)]
  let qualifier := match p.qualification with
    | none => some true
    | some q => readDistinct evidence q.identity
        [(roles.objectKind,instrument),(roles.document,facts.document),(roles.issuer,facts.issuer)]
  return ⟨evidence.classificationAt facts.actor p.actor.identity,
    evidence.classificationAt facts.issuer owner.issuer.identity,rank,relation,qualifier⟩

end CnLaw.Syntax.Static

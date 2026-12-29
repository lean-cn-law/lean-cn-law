import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Normative.EffectVerification

/-! A subordinate act performed on another body's decision. The grant and
the implementing act have independent, edition-checked source positions. -/
namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization CnLaw.EffectVerification
variable {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId}
  {s : Selected db key}

structure DecisionGrant (db : Registry E) where
  private mk ::
  {provision : ProvisionId}
  source : Selected db provision
  issuer : ObjectId
  grant : Cursor source
  conditions : List (Cursor source)
  restrictions : List (Cursor source)

def Predication.decisionGrants (p : Predication s) : Except Failure (List (DecisionGrant db)) := do
  unless p.modality == some .power do throw .wrongSource
  let actors := (p.subject.projectedGroup.map (·.members)).getD [p.subject]
  actors.mapM fun a => do
    return ⟨s, ← (← a.nominalHead).objectId,p.predicate,[],[]⟩

def Exercise.decisionGrant (x : Exercise s) : Except Failure (DecisionGrant db) := do
  let some a := x.power.subject | throw .missingEvidence
  return ⟨s, ← (← a.nominalHead).objectId,x.action,x.conditions ++ x.qualifications,x.prohibitions⟩

/-- Read an authority only from the numbered item actually containing its
governing verb. The requested targets must occur in the grant's own
complements, never in a neighboring condition, nomination or restriction. -/
def Cursor.numberedGrant (items : Cursor s) (name : Lean.Name)
    (targets : List Lean.Name) : Except Failure (DecisionGrant db) := do
  let verb ← query s name
  let some children := items.children | throw .invalidTree
  let [item] := children.filter (fun c => c.node.start ≤ verb.id && verb.id < c.id)
    | throw .wrongSource
  let some address := item.node.row.grammar.address | throw .wrongSource
  let x ← (← items.powerItem address).action name
  let args := x.arguments.filter (fun a =>
    [some UD.DepRel.obj, some .ccomp, some .xcomp].contains a.node.row.grammar.dependency)
  if targets.isEmpty then throw .missingEvidence
  for target in targets do
    let t ← query s target
    unless args.any (fun a => a.node.start ≤ t.id && t.id ≤ a.id) do throw .wrongSource
    let _ ← t.cursor.objectId
  x.decisionGrant

structure DecisionBasis (s : Selected db key) where
  private mk ::
  holder : ObjectId
  action : ObjectId
  basis : ObjectId
  issuers : List ObjectId
  predicate : Cursor s
  governing : Cursor s

def Predication.decisionBasis (p : Predication s) : Except Failure (DecisionBasis s) := do
  unless p.modality == some .power do throw .wrongSource
  let [phrase] := p.distributed | throw .missingEvidence
  let some (_,nominal) := phrase.adposition .obl | throw .wrongSource
  let members := (nominal.coordination.map (·.members)).getD [nominal]
  let pairs ← members.mapM fun m => do
    let some issuer ← m.nominalOwner | throw .missingEvidence
    return (issuer, ← (← m.nominalHead).objectId)
  let [basis] := (pairs.map Prod.snd).eraseDups | throw .conflict
  let issuers := pairs.map Prod.fst
  unless issuers.eraseDups.length == issuers.length do throw .conflict
  return ⟨← (← p.subject.nominalHead).objectId, ← p.predicate.objectId,basis,issuers,p.predicate,phrase⟩

structure DecisionBranch (s : Selected db key) where
  private mk ::
  governing : DecisionBasis s
  member : Cursor s
  scope : DecisionScope ObjectId ObjectId ObjectId ObjectId
  routes : List (DecisionGrant db)

/-- The cross-provision interpretation supplies the grants for this
target. Only issuers actually mentioned in the governing phrase can act. -/
def DecisionBasis.bindTarget (b : DecisionBasis s) (t : BoundTarget s)
    (owned : Bool) (grants : List (DecisionGrant db)) : Except Failure (DecisionBranch s) := do
  unless b.predicate.id == t.frame.predicate.id do throw .wrongSource
  let target ← (← t.member.nominalHead).objectId
  unless grants.all (fun g => g.source.ref == s.ref && g.source.edition == s.edition &&
    b.issuers.contains g.issuer) do throw .wrongSource
  let bodies := grants.map (·.issuer)
  unless bodies.eraseDups.length == bodies.length do throw .conflict
  let scope ← if owned then do
      let [owner] := t.modifiers.filter (·.node.row.grammar.dependency == some .nmod)
        | throw .missingEvidence
      let principal ← (← owner.nominalHead).objectId
      pure (DecisionScope.forOffices b.action [principal] (bodies.map (·,[target])))
    else pure (DecisionScope.forIssuers b.action [target] bodies)
  return ⟨b,t.member,scope,grants⟩

/-- Both observations receive the exact same selected grant and case. -/
structure DecisionCase (db : Registry E) (Subject Record Occasion : Type) where
  authority : DecisionGrant db
  action : ObjectId
  target : ObjectId
  office : Option ObjectId
  subject : Subject
  record : Record
  occasion : Occasion
  basis : ObjectId

omit [DecidableEq E] in
def DecisionBranch.assess {Subject Record Occasion : Type} (branch : DecisionBranch s)
    (holder issuer action target : ObjectId) (office : Option ObjectId)
    (subject : Subject) (record : Record) (occasion : Occasion)
    (competent decided : DecisionCase db Subject Record Occasion → FactStatus) : FactStatus :=
  let b := branch.governing
  match branch.routes.find? (·.issuer == issuer) with
  | none => .negated
  | some g =>
    decisionBasedExercise [branch.scope] (holder == b.holder) action target issuer office
      (DecisionCase.mk g action target office subject record occasion b.basis) competent decided

omit [DecidableEq E] in
/-- Establishment requires a covered case and two independent observations
on exactly that request. No such observation follows from the grant. -/
theorem DecisionBranch.established_iff {Subject Record Occasion : Type} (branch : DecisionBranch s)
    (holder issuer action target : ObjectId) (office : Option ObjectId)
    (subject : Subject) (record : Record) (occasion : Occasion)
    (competent decided : DecisionCase db Subject Record Occasion → FactStatus) :
    branch.assess holder issuer action target office subject record occasion competent decided = .established ↔
    (holder == branch.governing.holder) = true ∧
    branch.scope.covers action target issuer office = true ∧
    ∃ g, branch.routes.find? (·.issuer == issuer) = some g ∧
      (let req := DecisionCase.mk g action target office subject record occasion branch.governing.basis
       competent req = .established ∧ decided req = .established) := by
  cases h : branch.routes.find? (·.issuer == issuer) <;>
    simp [DecisionBranch.assess, h, decisionBasedExercise, FactStatus.all_eq_established_iff,
      FactStatus.ofBool_eq_established_iff, and_assoc]

end CnLaw.Syntax.Static

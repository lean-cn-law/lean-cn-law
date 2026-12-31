import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Audit

namespace SharedAdjunctNativeNegatives
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel CnLaw.Organization CnLaw.Objects

private def archive {E : Type} [DecidableEq E] (articles : List (Article E Label Bindings))
    (ref : E → Option CnLaw.Edition.Reference) (editions : List E)
    (printed : ProvisionId → E → Option (ArticleId × String × String)) : Option (Registry E) := do
  let pin := fun (id : ProvisionId) (e : E) => do
    let edition ← ref e
    let (number,paragraph,text) ← printed id e
    return (⟨id,⟨"fixture","fixture-digest",number,[← paragraph.toNat?]⟩,.paragraph paragraph,
      LawSource.SourceText.inEdition edition number paragraph text⟩ : Site)
  (registry ref (fun id r => do
    let e ← editions.find? (fun e => ref e == some r)
    pin id e) pin articles).toOption

private def field {E : Type} {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (name : Lean.Name) : Option (Cursor s) := (query s name).toOption.map (·.cursor)

private def edit {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (change : Nat → Row Label Bindings → Row Label Bindings) : Option (Registry E) := do
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) => change i row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text)
  let replace (k : ProvisionId) (atEdition : E) : Except Failure (Record Label Bindings) :=
    if k == key && atEdition == s.edition then .ok ⟨s.record.site,tree⟩ else db.record k atEdition
  return {db with record := replace}

namespace Local
edition_family for registered "native-shared-negative-controls" titled "Synthetic role and enumeration controls" where
  enacted ("2020-01-01", 20200101)

/-- expected a predicate head or conjunct in the condition -/
#guard_msgs (error, substring := true) in
formalized_article rejectedStandalone1 retained_from .enacted2020 where
  | S rejected source 901 "1"
    | VERB
      | S .conditional condition
        | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approval"⟩ => { explanation := "Actual negative-control source occurrence." }
        | VERB "执行" .obj => model executeCase : CnLaw.Objects.ObjectId := ⟨"test.execution"⟩ => { explanation := "Actual negative-control source occurrence." }
      | VERB
        | VERB "逮捕"

/-- ambiguous condition predicates require a grouping -/
#guard_msgs (error, substring := true) in
formalized_article rejectedStandalone2 retained_from .enacted2020 where
  | S rejected source 902 "1"
    | VERB
      | S .conditional condition
        | VERB
          | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approval"⟩ => { explanation := "Actual negative-control source occurrence." }
          | VERB "决定" .conj => model authorize : CnLaw.Objects.ObjectId := ⟨"test.decision"⟩ => { explanation := "Actual negative-control source occurrence." }
        | VERB "执行" => model executeCase : CnLaw.Objects.ObjectId := ⟨"test.execution"⟩ => { explanation := "Actual negative-control source occurrence." }
      | VERB
        | VERB "逮捕"

formalized_article rejectedStandalone3 retained_from .enacted2020 where
  | S rejected source 903 "1"
    | VERB
      | VERB "批准"
      | CCONJ "或者" .any
      | VERB "决定" .conj

/-- mixed condition links -/
#guard_msgs (error, substring := true) in
formalized_article rejectedStandalone4 retained_from .enacted2020 where
  | S rejected source 904 "1"
    | VERB
      | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approve"⟩ => { explanation := "Actual negative-control source occurrence." }
      | CCONJ "或者" .any
      | VERB "决定" .conj => model decideCase : CnLaw.Objects.ObjectId := ⟨"test.decideCase"⟩ => { explanation := "Actual negative-control source occurrence." }
      | CCONJ "并" .all
      | VERB "执行" .conj => model executeCase : CnLaw.Objects.ObjectId := ⟨"test.executeCase"⟩ => { explanation := "Actual negative-control source occurrence." }

/-- misplaced condition coordinator -/
#guard_msgs (error, substring := true) in
formalized_article rejectedStandalone5 retained_from .enacted2020 where
  | S rejected source 905 "1"
    | VERB
      | CCONJ "或者" .any
      | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approve"⟩ => { explanation := "Actual negative-control source occurrence." }
      | VERB "决定" .conj => model decideCase : CnLaw.Objects.ObjectId := ⟨"test.decideCase"⟩ => { explanation := "Actual negative-control source occurrence." }

formalized_article rejectedStandalone6 retained_from .enacted2020 where
  | S rejected source 906 "1"
    | VERB
      | S .conditional
        | VERB "批准"
      | VERB
        | VERB "执行"
      | VERB
        | VERB "决定"

formalized_article rejectedStandalone7 retained_from .enacted2020 where
  | S rejected source 907 "1"
    | VERB
      | ADP .adjunction condition
        | ADP "依照"
        | NOUN "规定"
      | ADP .adjunction condition
        | NOUN "途径" => model route : CnLaw.Objects.ObjectId := ⟨"route"⟩ => { explanation := "Actual negative-control source occurrence." }
      | VERB
        | VERB "管理"

/-- condition must name a unique operand within this scope -/
#guard_msgs (error, substring := true) in
formalized_article rejectedStandalone8 retained_from .enacted2020 where
  | S rejected source 908 "1"
    | VERB
      | ADP .adjunction condition
        | ADP "依照"
        | NOUN "法律" => model statute : CnLaw.Objects.ObjectId := ⟨"law"⟩ => { explanation := "Actual negative-control source occurrence." }
        | NOUN "规定" => model basis : CnLaw.Objects.ObjectId := ⟨"basis"⟩ => { explanation := "Actual negative-control source occurrence." }
      | ADP .adjunction condition
        | NOUN "途径" => model route : CnLaw.Objects.ObjectId := ⟨"route"⟩ => { explanation := "Actual negative-control source occurrence." }
      | VERB
        | VERB "管理"

formalized_article rejectedStandalone9 retained_from .enacted2020 where
  | S rejected source 909 "1"
    | VERB
      | PART "的" [] , { explanation := "没有父关系。" }


private def refusal (a : Article Edition Label Bindings) (number : Nat) (printed : String) :
    Bool := (show Option Bool from do
  let id := a.key `rejected
  let db ← archive [a] articlePreparedWindows.referenceFor? articleOrdinals.editions
    (fun k _ => if k == id then some (ArticleId.ordinary number,"1",printed) else none)
  let s ← (db.atEdition id .enacted2020).toOption
  let root ← (query s `rejected).toOption
  return root.conditionInputs.toOption.isNone).getD false

-- The original observed lexical VERB has an illegal object role, not a
-- neutral mention. The malformed scope must not silently retain only approve.
-- Ungrouped competing predicate heads are not an implicitly authorized
-- conjunction. Preserve the original negative rather than accepting all three.
#guard refusal rejectedStandalone3 903 "批准或者决定"
#guard refusal rejectedStandalone7 907 "依照规定途径管理"

-- The source particle retains a physical parent link; that link alone must
-- never produce an inherited legal relation or meaningful model.
private def orphanInheritance : Bool := (show Option Bool from do
  let id := rejectedStandalone9.key `rejected
  let db ← archive [rejectedStandalone9] articlePreparedWindows.referenceFor? articleOrdinals.editions
    (fun k _ => if k == id then some (909,"1","的") else none)
  let s ← (db.atEdition id .enacted2020).toOption
  let root ← field s `rejected
  let [host] ← root.children | none
  let [particle] ← host.children | none
  return particle.node.row.grammar.references == [.parent 0] &&
    host.node.row.grammar.link.isNone && particle.bound.toOption.isNone).getD false
#guard orphanInheritance



formalized_article focalConditionControls retained_from .enacted2020 where
  | S oneFocus source 906 "2"
    | NOUN "holder" .nsubj => model holder : ObjectId := ⟨"fixture.holder"⟩ => { explanation := "Actual holder." }
    | VERB
      | S .conditional
        | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Procedural actor." }
        | VERB condition approve
          | VERB "approve" => model approve : ObjectId := ⟨"fixture.approve"⟩ => { explanation := "Procedure." }
      | VERB model force : NKind := .prohibition
        | VERB "execute" => model execute : ObjectId := ⟨"fixture.execute"⟩ => { explanation := "Actual legal action." }
  | S twoFocus source 906 "3"
    | NOUN "holder" .nsubj => model holder : ObjectId := ⟨"fixture.holder"⟩ => { explanation := "Actual holder." }
    | VERB
      | S .conditional
        | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Procedural actor." }
        | VERB condition approve
          | VERB "approve" => model approve : ObjectId := ⟨"fixture.approve"⟩ => { explanation := "Procedure." }
      | VERB model force : NKind := .prohibition
        | VERB "execute" => model execute : ObjectId := ⟨"fixture.execute"⟩ => { explanation := "Actual legal action." }
      | VERB model secondForce : NKind := .prohibition
        | VERB "decide" => model decideCase : ObjectId := ⟨"fixture.decide"⟩ => { explanation := "Competing focal action." }

-- A proof client in a different module can express every checked stage
-- with its actual selected-source type, and consumes the canonical reader.
private theorem composeProcedureStages {E : Type} [DecidableEq E] {db : Registry E}
    {key : ProvisionId} {s : Selected db key} {name : Lean.Name} (root : Hit s name)
    (g : ProcedureGeometry s) (located : LocatedConditionPlan s)
    (steps : List (ProcedureStep s)) (source : SourceConditionPlan) (action : ObjectId)
    (geometry : root.procedureGeometry = .ok g)
    (condition : root.conditionPlan = .ok located)
    (needed : g.readSteps located = .ok steps)
    (certified : located.certify (steps.map (·.predicate)) = .ok source)
    (actual : g.act.objectId = .ok action) :
    ∃ p, root.procedure = .ok p ∧ p.plan = located.plan :=
  root.procedure_fromChecks g located steps source action geometry condition needed certified actual

private def focusCheck : Bool := (show Option Bool from do
  let one := focalConditionControls.key `oneFocus
  let two := focalConditionControls.key `twoFocus
  let db ← archive [focalConditionControls] articlePreparedWindows.referenceFor? articleOrdinals.editions
    (fun k _ => if k == one then some (906,"2","holderauthorityapproveexecute")
      else if k == two then some (906,"3","holderauthorityapproveexecutedecide") else none)
  let s ← (db.atEdition one .enacted2020).toOption
  let root ← (query s `oneFocus).toOption
  let p ← root.procedure.toOption
  guard (p.action == ⟨"fixture.execute"⟩ && p.plan.inputs == [`oneFocus.approve])
  let geometry ← root.procedureGeometry.toOption
  let located ← root.conditionPlan.toOption
  let steps ← (geometry.readSteps located).toOption
  let [step] := steps | none
  let certified ← (located.certify (steps.map (·.predicate))).toOption
  guard (step.input == `oneFocus.approve && step.action == ⟨"fixture.approve"⟩ &&
    step.actor == .object ⟨"fixture.authority"⟩ && certified.site == s.record.site &&
    certified.anchors == [(`oneFocus.approve,step.predicate.id)] &&
    geometry.act.objectId.toOption == some p.action)
  let (prepared,_) ← (interpretLocated root).toOption
  guard (prepared.inputs == p.plan.inputs &&
    [FactStatus.established,.negated,.undetermined].all (fun value =>
      prepared.evaluate (fun _ => value) == p.plan.evaluate (fun _ => value)))
  let t ← (db.atEdition two .enacted2020).toOption
  let bad ← (query t `twoFocus).toOption
  let .error .wrongSource := bad.procedureGeometry | none
  let .error .wrongSource := bad.procedure | none
  return true).getD false
#guard focusCheck


-- Explicit nested AND/OR and actual subordinate scope remain valid.
-- No printed token determines its logical operation.
formalized_article positiveGeometry retained_from .enacted2020 where
  | S explicitScope source 950 "1"
    | VERB
      | S .conditional .all condition
        | VERB "approve" => model approve : ObjectId := ⟨"fixture.approve"⟩ => { explanation := "Actual first premise." }
        | CCONJ "and" .all
        | VERB .conj .any
          | VERB "review" => model review : ObjectId := ⟨"fixture.review"⟩ => { explanation := "First inner alternative." }
          | CCONJ "or" .any
          | VERB "confirm" .conj => model confirm : ObjectId := ⟨"fixture.confirm"⟩ => { explanation := "Second inner alternative." }
      | VERB "execute"
  | S adpScope source 951 "1"
    | VERB
      | ADP .adjunction .advmod condition
        | ADP "under"
        | NOUN .obl condition basis
          | ADJ "applicable" .amod => model qualifier : ObjectId := ⟨"fixture.applicable"⟩ => { explanation := "Actual qualification." }
          | NOUN "law" => model basis : ObjectId := ⟨"fixture.law"⟩ => { explanation := "One actual nominal head." }
      | VERB "act"
  | S ordinaryArguments source 952 "1"
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Actual actor." }
    | VERB
      | VERB "act" => model act : ObjectId := ⟨"fixture.action"⟩ => { explanation := "Ordinary governing action." }
      | NOUN "item" .obj => model item : ObjectId := ⟨"fixture.item"⟩ => { explanation := "Actual object." }

private def positiveChecks : Bool := (show Option Bool from do
  let explicit := positiveGeometry.key `explicitScope
  let adp := positiveGeometry.key `adpScope
  let ordinary := positiveGeometry.key `ordinaryArguments
  let db ← archive [positiveGeometry] articlePreparedWindows.referenceFor? articleOrdinals.editions
    (fun k _ => if k == explicit then some (950,"1","approveandrevieworconfirmexecute")
      else if k == adp then some (951,"1","underapplicablelawact")
      else if k == ordinary then some (952,"1","actoractitem") else none)
  let e ← (db.atEdition explicit .enacted2020).toOption
  let root ← (query e `explicitScope).toOption
  let (plan,inputs) ← root.conditionInputs.toOption
  let states : List FactStatus := [.established,.negated,.undetermined]
  guard (plan.inputs == [`explicitScope.approve,`explicitScope.review,`explicitScope.confirm] &&
    inputs.length == 3 && states.all fun x => states.all fun y => states.all fun z =>
      plan.evaluate (fun field => if field == `explicitScope.approve then x
        else if field == `explicitScope.review then y else if field == `explicitScope.confirm then z else .undetermined) == x.and (y.or z))
  let s ← (db.atEdition adp .enacted2020).toOption
  let root ← (query s `adpScope).toOption
  let basis ← field s `adpScope.basis
  let qualifier ← field s `adpScope.qualifier
  let (plan,inputs) ← root.conditionInputs.toOption
  let [input] := inputs | none
  let (head,qualifiers) ← input.owner.nominalStructure.toOption
  guard (input.binding.id == basis.id && head.id == basis.id && qualifiers.map (·.id) == [qualifier.id] &&
    plan.inputs == [`adpScope.basis] && states.all fun x =>
      plan.evaluate (fun name => if name == `adpScope.basis then x else .undetermined) == x)
  let s ← (db.atEdition ordinary .enacted2020).toOption
  let root ← (query s `ordinaryArguments).toOption
  let actor ← field s `ordinaryArguments.actor
  let act ← field s `ordinaryArguments.act
  let item ← field s `ordinaryArguments.item
  let p ← act.predicateContentFor none |>.toOption
  return p.subject.any (·.id == actor.id) && p.object.any (·.id == item.id) && root.conditionInputs.toOption.isNone).getD false
#guard positiveChecks

end Local
end SharedAdjunctNativeNegatives

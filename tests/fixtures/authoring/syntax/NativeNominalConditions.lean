import tests.fixtures.authoring.support.StaticSourceFixture
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeNominalConditionStatic
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
variable {E : Type} [DecidableEq E]

def archive (articles : List (Static.Article E Label Bindings))
    (ref : E → Option CnLaw.Edition.Reference) (editions : List E)
    (printed : ProvisionId → E → Option (ArticleId × String × Nat × String)) : Option (Registry E) := do
  let pin := fun (id : ProvisionId) (e : E) => do
    let edition ← ref e
    let (number,paragraph,path,text) ← printed id e
    return (⟨id,⟨"fixture","nominal-condition-digest",number,[path]⟩,.paragraph paragraph,
      LawSource.SourceText.inEdition edition number paragraph text⟩ : Site)
  (registry ref (fun id r => do
    let e ← editions.find? (fun e => ref e == some r)
    pin id e) pin articles).toOption

def selectedEdit {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (edit : Nat → Row Label Bindings → Row Label Bindings) : Option (Registry E) := do
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) => edit i row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text && rows != s.record.tree.rows && !validate s s.record.site rows)
  return {db with record := fun k e => if k == key && e == s.edition then .ok ⟨s.record.site,tree⟩ else db.record k e}

def states := [FactStatus.established,.negated,.undetermined]
def fid (name : String) : ObjectId := ⟨"fixture." ++ name⟩

end NativeNominalConditionStatic

namespace NativeNominalConditions
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization NativeNominalConditionStatic
open AuthoringFixtureSupport (field atPath)

edition_family for registered "native-nominal-conditions" titled "Native nominal conditions" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)

formalized_article authorFixture retained_from .enactedinitial where
  | S phrase source 1 "1"
    | S model obligation := CnLaw.NKind.duty
      | NOUN condition head export_term qualifiedTerm as property
        | ADJ "public" .amod => model qualifier : ObjectId := ⟨"fixture.qualifier"⟩ => { explanation := "Independent attribute." }
        | NOUN "resource" => model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Actual condition object." }
      | VERB "protect"
  | S standalone source 1 "2"
    | S
      | NOUN
        | NOUN condition head as property
          | ADJ "qualified" .amod => model qualifier : ObjectId := ⟨"fixture.standaloneQualifier"⟩ => { explanation := "Independent qualification." }
          | NOUN "object" => model head : ObjectId := ⟨"fixture.standaloneHead"⟩ => { explanation := "Actual condition without an authored rule." }
    | S
      | NOUN "other" => model other : ObjectId := ⟨"fixture.other"⟩ => { explanation := "Independent clause." }
  | S compound source 1 "3"
    | NOUN export_term compoundTerm as property
      | NOUN "household" .compound => model qualifier : ObjectId := ⟨"fixture.household"⟩ => { explanation := "Actual compound modifier." }
      | NOUN "practice" => model head : ObjectId := ⟨"fixture.practice"⟩ => { explanation := "Actual head." }

private def baseRegistry (a : Static.Article Edition Label Bindings) := archive [a] editionFamily.reference? [.enactedinitial,.amendedlater]
  (fun k _ => if k == a.key `phrase then some (1,"1",1,"publicresourceprotect")
    else if k == a.key `standalone then some (1,"2",2,"qualifiedobjectother")
    else if k == a.key `compound then some (1,"3",3,"householdpractice")
    else if k == a.key `wrong then some (1,"3",3,"publicresource") else none)
private def nominalChecks : Option Bool := do
  let db ← baseRegistry authorFixture
  let s ← (db.atEdition (authorFixture.key `phrase) .enactedinitial).toOption
  let property ← field s `phrase.property
  let (head,qs) ← property.nominalStructure.toOption
  let term ← (s.term `phrase.qualifiedTerm).toOption
  let (th,tq) ← term.origin.nominalStructure.toOption
  let h ← (query s `phrase).toOption
  let (plan,inputs) ← h.conditionInputs.toOption
  let [operand] := inputs | none
  guard (head.id == (← atPath s [0,0,1]).id && head.objectId.toOption == some (fid "head") &&
    qs.length == 1 && qs.head?.any (fun q => q.objectId.toOption == some (fid "qualifier")) &&
    th.id == head.id && tq.map (·.id) == qs.map (·.id) && operand.binding.id == head.id &&
    operand.owner.id == property.id && plan.inputs == [`phrase.head] && property.node.row.input != some `phrase.property &&
    states.all fun status => plan.evaluate (fun key => if key == `phrase.head then status else .undetermined) == status)
  let q ← field s `phrase.qualifier
  let bad ← selectedEdit s (fun i row => if i == q.id then {row with grammar := {row.grammar with dependency := some .obj}} else row)
  let badS ← (bad.atEdition (authorFixture.key `phrase) .enactedinitial).toOption
  let badProperty ← field badS `phrase.property
  guard (badProperty.nominalStructure.toOption.isNone)
  let standalone ← (db.atEdition (authorFixture.key `standalone) .enactedinitial).toOption
  let root ← (query standalone `standalone).toOption
  let (plan,ins) ← root.conditionInputs.toOption
  let [input] := ins | none
  guard (input.binding.id == (← atPath standalone [0,0,0,1]).id && input.binding.objectId.toOption == some (fid "standaloneHead") &&
    states.all fun status => plan.evaluate (fun key => if key == `standalone.head then status else .undetermined) == status)
  let compound ← (db.atEdition (authorFixture.key `compound) .enactedinitial).toOption
  let property ← field compound `compound.property
  let (h,qs) ← property.nominalStructure.toOption
  let t ← (compound.term `compound.compoundTerm).toOption
  let (th,tq) ← t.origin.nominalStructure.toOption
  return h.objectId.toOption == some (fid "practice") && qs.map (fun q => q.objectId.toOption) == [some (fid "household")] && th.id == h.id && tq.map (·.id) == qs.map (·.id)
#guard nominalChecks == some true

formalized_article invalidFixture retained_from .enactedinitial where
  | S wrong source 1 "3"
    | NOUN as property
      | ADJ "public" .amod => model qualifier : ObjectId := ⟨"fixture.qualifier"⟩ => { explanation := "Attribute." }
      | NOUN "resource" => model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Actual head." }

-- The former elaborator rejected a missing input name; the static compiler
-- preserves unresolved evidence, which the actual selected query must reject.
#guard (show Option Bool from do
  let db ← baseRegistry invalidFixture
  let selected ← (db.atEdition (invalidFixture.key `wrong) .enactedinitial).toOption
  let property ← field selected `wrong.property
  let broken ← selectedEdit selected (fun i row => if i == property.id then {row with input := some `wrong.missing} else row)
  let bad ← (broken.atEdition (invalidFixture.key `wrong) .enactedinitial).toOption
  let root ← (query bad `wrong).toOption
  return match interpret root with | .error (.unresolvedInput n) => n == `wrong.missing | _ => false).getD false

-- An observed relative head and the independently named legal basis and
-- object use one condition plan. The enclosing noun is not an extra fact.
formalized_article relativeEvidence retained_from .enactedinitial where
  | S deprivation source 1 "4"
    | NOUN as affected
      | S .adjunction .acl
        | ADP .adjunction .obl condition basis
          | ADP "under", { explanation := "Applicable basis for this event." }
          | NOUN "law" .obl => model basis : ObjectId := ⟨"fixture.basis"⟩ => { explanation := "Actual legal basis." }
        | AUX "was" .aux, { explanation := "Passive marker." }
        | VERB condition event
          | VERB "deprived" => model event : ObjectId := ⟨"fixture.event"⟩ => { explanation := "Observed deprivation." }
        | NOUN .obj condition target
          | NOUN "licence" => model target : ObjectId := ⟨"fixture.licence"⟩ => { explanation := "Actual deprived object." }
        | PART "who", { explanation := "Relative marker." }
      | NOUN "person" => model patient : ObjectId := ⟨"fixture.patient"⟩ => { explanation := "Affected person." }

private def relativeRegistry := archive [relativeEvidence] editionFamily.reference? [.enactedinitial,.amendedlater]
  (fun k _ => if k == relativeEvidence.key `deprivation then some (1,"4",4,"underlawwasdeprivedlicencewhoperson") else none)
-- The existing selected relative-clause reader supplies the actual event,
-- direct target and explicit oblique basis. Bind them to the sole condition
-- plan without converting the legal basis into an object or guessing an actor.
private def relativePlan {db : Registry Edition} {key : ProvisionId} (s : Selected db key)
    (rootName affectedName : Lean.Name) : Option (CompiledCondition Facts × List (Lean.Name × FactKey Nat)) := do
  let root ← (query s rootName).toOption
  let (plan,inputs) ← root.conditionInputs.toOption
  let holder ← field s affectedName
  let (_,attachments) ← holder.nominalStructure.toOption
  let [relative] := attachments | none
  let [p] ← relative.relativePredications.toOption | none
  let (source,subjectQualifications,objectQualifications) ← p.qualifiedSourceOccurrence.toOption
  guard (source.subject.isNone && source.predicate.identity.isSome && source.object.isSome)
  let rows ← inputs.mapM fun input => do
    let bound ← input.binding.objectId.toOption
    let role ← if input.binding.id == source.predicate.occurrence then
      some (FactRole.clauseObservation source subjectQualifications objectQualifications none)
    else if source.object.any (·.occurrence == input.binding.id) || source.obliques.any (fun o => o.members.any (·.occurrence == input.binding.id)) then
      some (FactRole.state (fid "relative.case") bound)
    else none
    return (input.name,(⟨s.record.site,input.binding.id,0,role⟩ : FactKey Nat))
  return (plan,rows)

private def relativeChecks : Option Bool := do
  let db ← relativeRegistry
  let s ← (db.atEdition (relativeEvidence.key `deprivation) .enactedinitial).toOption
  let root ← (query s `deprivation).toOption
  let (plan,inputs) ← root.conditionInputs.toOption
  let keys := [`deprivation.basis,`deprivation.event,`deprivation.target]
  let ids := [fid "basis",fid "event",fid "licence"]
  let actual ← inputs.mapM fun i => i.binding.objectId.toOption
  let (realPlan,demands) ← relativePlan s `deprivation `deprivation.affected
  let bound ← (bindConditionObservations realPlan demands).toOption
  guard (realPlan.inputs == keys && plan.inputs == keys && actual == ids && inputs.map (·.name) == keys &&
    states.all fun a => states.all fun b => states.all fun c =>
      bound.evaluate ((demands.map Prod.snd).zip [a,b,c]) == a.and (b.and c))
  let event ← field s `deprivation.event
  let broken ← selectedEdit s (fun i row => if i == event.id then {row with value := row.value.map (List.map fun b => {b with identity := none})} else row)
  let bad ← (broken.atEdition (relativeEvidence.key `deprivation) .enactedinitial).toOption
  return (relativePlan bad `deprivation `deprivation.affected).isNone
#guard relativeChecks == some true

-- A native relative operation with no explicit observed condition
-- operands remains a grammatical group, not a fabricated rule input.
formalized_article nativeRelative retained_from .enactedinitial where
  | S category source 1 "5"
    | NOUN as qualified
      | S .adjunction .acl as registrationClause
        | ADV "not" .advmod => model polarity : SourceOperation := .negation => { explanation := "Only the relative event is negated." }
        | VERB "registered" => model registration : ObjectId := ⟨"fixture.registration"⟩ => { explanation := "Actual event." }
      | NOUN "company" => model company : ObjectId := ⟨"fixture.company"⟩ => { explanation := "Qualified class." }

#guard (show Option Bool from do
  let db ← archive [nativeRelative] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k _ => if k == nativeRelative.key `category then some (1,"5",5,"notregisteredcompany") else none)
  let s ← (db.atEdition (nativeRelative.key `category) .enactedinitial).toOption
  let h ← (query s `category).toOption
  let relative ← field s `category.registrationClause
  let marker ← field s `category.polarity
  let registration ← field s `category.registration
  let [predicate] ← relative.relativePredications.toOption | none
  let source ← predicate.sourceOccurrence.toOption
  guard (source.predicate.occurrence == registration.id && source.predicate.identity == some (fid "registration") &&
    source.negation == some marker.id && s.record.tree.rows.all (·.input.isNone) &&
    (match interpret h with | .error .missingRoot => true | _ => false))
  -- A bare empty logical group is still invalid: an independent same-text
  -- archive selection does not manufacture a fact to satisfy it.
  let malformed ← selectedEdit s (fun i row => if i == relative.id then {row with group := some (.not .all)} else row)
  let selected ← (malformed.atEdition (nativeRelative.key `category) .enactedinitial).toOption
  let root ← (query selected `category).toOption
  return selected.record.tree.rows.all (·.input.isNone) &&
    (match interpret root with | .error .missingOperand => true | _ => false)).getD false

-- In a genuinely varying retained tree, an absent basis does not enter
-- the earlier condition plan, and the lexical head survives both editions.
formalized_article retainedRelative retained_from .enactedinitial source 1 where
  | S varying source "6" retained_from .enactedinitial through .enactedinitial
      source "6" retained_from .amendedlater
    | NOUN as affected
      | S .adjunction .acl
        | ADP .adjunction .obl retained_from .amendedlater condition legalBasis
          | ADP "under", { explanation := "Later explicit legal basis." }
          | NOUN "law" .obl => model legalBasis : ObjectId := ⟨"fixture.retainedBasis"⟩ => { explanation := "Applicable later." }
        | VERB condition action
          | VERB "deprived" => model action : ObjectId := ⟨"fixture.retainedAct"⟩ => { explanation := "Actual event." }
        | NOUN .obj condition right
          | NOUN "licence" => model right : ObjectId := ⟨"fixture.retainedTarget"⟩ => { explanation := "Actual object." }
      | NOUN "person" => model who : ObjectId := ⟨"fixture.retainedParty"⟩ => { explanation := "Affected party." }

private def retainedChecks (edition : Edition) := (show Option Bool from do
  let db ← archive [retainedRelative] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k e => if k == retainedRelative.key `varying then some (1,"6",6,if e == .enactedinitial then "deprivedlicenceperson" else "underlawdeprivedlicenceperson") else none)
  let s ← (db.atEdition (retainedRelative.key `varying) edition).toOption
  let root ← (query s `varying).toOption
  let (plan,inputs) ← root.conditionInputs.toOption
  let action ← field s `varying.action
  let (realPlan,demands) ← relativePlan s `varying `varying.affected
  let expected := if edition == .enactedinitial then [`varying.action,`varying.right] else [`varying.legalBasis,`varying.action,`varying.right]
  let bound ← (bindConditionObservations realPlan demands).toOption
  return realPlan.inputs == expected && plan.inputs == expected && inputs.map (·.name) == expected && action.objectId.toOption == some (fid "retainedAct") &&
    bound.evaluate (demands.map (fun (_,k) => (k,.established))) == .established &&
    bound.evaluate (demands.map (fun (name,k) => (k,if name == `varying.action then .negated else .established))) == .negated).getD false
#guard [Edition.enactedinitial,.amendedlater].all retainedChecks

-- Whole named phrases use the true syntactic head, even when two distinct
-- terms and their heads share the same printed spelling.
formalized_article completeNativeTerm retained_from .enactedinitial where
  | S localRule source 11 "1"
    | NOUN .nsubj export_term actualTerm
      | ADJ "local" .amod => model qualifier : ObjectId := ⟨"fixture.localQualifier"⟩ => { explanation := "Qualifier." }
      | NOUN "rule" => model head : ObjectId := ⟨"fixture.localRule"⟩ => { explanation := "Actual head." }
    | VERB model duty : NKind := .duty
      | VERB "applies" => model action : ObjectId := ⟨"fixture.applicable"⟩ => { explanation := "Predicate." }
  | S otherRule source 11 "2"
    | NOUN .nsubj export_term actualTerm
      | NOUN "local" .compound => model qualifier : ObjectId := ⟨"fixture.otherQualifier"⟩ => { explanation := "Qualifier." }
      | NOUN "rule" => model head : ObjectId := ⟨"fixture.otherRule"⟩ => { explanation := "Distinct actual head." }
    | VERB model duty : NKind := .duty
      | VERB "applies" => model action : ObjectId := ⟨"fixture.applicable"⟩ => { explanation := "Predicate." }

formalized_article completeNativeReuse retained_from .enactedinitial where
  | S reuse source 11 "3"
    | NOUN "localrule" => use_term localRule.actualTerm as reused => { explanation := "Same complete term." }

private def termRegistry := archive [completeNativeTerm,completeNativeReuse] editionFamily.reference? [.enactedinitial,.amendedlater]
  (fun k _ => if k == completeNativeTerm.key `localRule then some (11,"1",1,"localruleapplies")
    else if k == completeNativeTerm.key `otherRule then some (11,"2",2,"localruleapplies")
    else if k == completeNativeReuse.key `reuse then some (11,"3",3,"localrule") else none)
private def headOfTerm (owner key : Lean.Name) : Option ObjectId := do
  let db ← termRegistry
  let s ← (db.atEdition (completeNativeTerm.key owner) .enactedinitial).toOption
  let term ← (s.term key).toOption
  (← term.origin.nominalHead.toOption).objectId.toOption
private def reusedHead : Option ObjectId := do
  let db ← termRegistry
  let s ← (db.atEdition (completeNativeReuse.key `reuse) .enactedinitial).toOption
  let h ← field s `reuse.reused
  let [name] := h.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let ref ← (h.resolve name).toOption
  (← ref.origin.nominalHead.toOption).objectId.toOption
example : headOfTerm `localRule `localRule.actualTerm = some (fid "localRule") := by decide +kernel
example : headOfTerm `otherRule `otherRule.actualTerm = some (fid "otherRule") := by decide +kernel
example : reusedHead = some (fid "localRule") := by decide +kernel
#guard headOfTerm `localRule `localRule.actualTerm != headOfTerm `otherRule `otherRule.actualTerm
private def termChecks : Option Bool := do
  let db ← termRegistry
  let s ← (db.atEdition (completeNativeTerm.key `localRule) .enactedinitial).toOption
  let other ← (db.atEdition (completeNativeTerm.key `otherRule) .enactedinitial).toOption
  let t ← (s.term `localRule.actualTerm).toOption
  let head ← field s `localRule.head
  let qualifier ← field s `localRule.qualifier
  let actual ← t.origin.nominalHead.toOption
  guard (t.spelling == "localrule" && actual.id == head.id && actual.id != qualifier.id &&
    (other.term `localRule.actualTerm).toOption.isNone && (s.term `otherRule.actualTerm).toOption.isNone && t.origin.id == (← atPath s [0]).id &&
    (← atPath s [1]).id != t.origin.id && (atPath s [99]).isNone)
  -- Independent selected malformed trees, same literal quote and term key.
  let edits : List (Nat × (Row Label Bindings → Row Label Bindings)) :=
    [(qualifier.id,fun row => {row with grammar := {row.grammar with dependency := none}}),
     (head.id,fun row => {row with grammar := {row.grammar with dependency := some .amod}})]
  for (target,edit) in edits do
    let bad ← selectedEdit s (fun i row => if i == target then edit row else row)
    let selected ← (bad.atEdition (completeNativeTerm.key `localRule) .enactedinitial).toOption
    let term ← (selected.term `localRule.actualTerm).toOption
    guard (term.origin.nominalStructure.toOption.isNone || term.origin.nominalHead.toOption.isNone)
  let duplicate ← selectedEdit s (fun i row => if i == qualifier.id then {row with exports := [`localRule.actualTerm]} else row)
  let selected ← (duplicate.atEdition (completeNativeTerm.key `localRule) .enactedinitial).toOption
  return (selected.term `localRule.actualTerm).toOption.isNone
#guard termChecks == some true
-- A repeated request is a repeated query, not a second declaration. The
-- authoritative registry uniquely indexes one declaring node.
#guard (show Option Bool from do
  let db ← termRegistry
  let s ← (db.atEdition (completeNativeTerm.key `localRule) .enactedinitial).toOption
  let results := [`otherRule.actualTerm,`localRule.actualTerm,`localRule.actualTerm].map (fun name =>
    (s.term name).toOption.bind (fun t => t.origin.nominalHead.toOption.map (·.id)))
  let h ← field s `localRule.head
  return results == [none,some h.id,some h.id]).getD false

end NativeNominalConditions

namespace NativeSharedSubjectCase
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel NativeNominalConditionStatic
open AuthoringFixtureSupport (field atPath)
edition_family for registered "native-shared-subject-case" titled "Actual common subject and alternative recipients" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S reward source 1 "1"
    | NOUN .nsubj condition
      | NOUN "authority" => model authority : ObjectId := ⟨"fixture.sharedCase.authority"⟩ => { explanation := "Actual shared subject." }
    | VERB model rule := reward.kind
      | VERB "rewards" => model kind : NKind := .other => { explanation := "Applicable award rule, not performance." }
      | NOUN .obj .any as recipients condition
        | NOUN "workers" => model worker : ObjectId := ⟨"fixture.sharedCase.worker"⟩ => { explanation := "One independently qualifying recipient." }
        | CCONJ "or"
        | NOUN "volunteers" .conj => model volunteer : ObjectId := ⟨"fixture.sharedCase.volunteer"⟩ => { explanation := "Another independently qualifying recipient." }
    | PUNCT "."

private structure RewardCase where
  actor : ObjectId
  event : ObjectId
  person : ObjectId
  deriving DecidableEq
private def registry48 := archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
  (fun k _ => if k == fixture.key `reward then some (1,"1",1,"authorityrewardsworkersorvolunteers.") else none)
private def sourceDemands {db : Registry Edition} {key : ProvisionId} (s : Selected db key)
    (occasion : RewardCase) : Option (CompiledCondition Facts × List (Lean.Name × FactKey RewardCase)) := do
  let root ← (query s `reward).toOption
  let (plan,inputs) ← root.conditionInputs.toOption
  let subject ← root.cursor.role .nsubj
  let authority ← field s `reward.authority
  let recipients ← field s `reward.recipients
  let members ← recipients.projectedGroup
  let worker ← field s `reward.worker
  let volunteer ← field s `reward.volunteer
  guard (members.members.map (·.id) == [worker.id,volunteer.id] && (← subject.nominalHead.toOption).id == authority.id &&
    recipients.node.row.group == some .any && inputs.map (·.binding.id) == [authority.id,worker.id,volunteer.id])
  let keys ← inputs.mapM fun i => do
    let actual ← i.binding.objectId.toOption
    let who := if i.binding.id == authority.id then occasion.actor else occasion.person
    return (i.name,(⟨s.record.site,i.binding.id,occasion,.state who actual⟩ : FactKey RewardCase))
  return (plan,keys)
private def actualCase : RewardCase := ⟨fid "sharedCase.actualActor",fid "sharedCase.actualEvent",fid "sharedCase.actualPerson"⟩
private def assess (scope actor first second : FactStatus) (edition : Edition) : Option FactStatus := do
  let db ← registry48
  let s ← (db.atEdition (fixture.key `reward) edition).toOption
  let (plan,keys) ← sourceDemands s actualCase
  let facts := (keys.map Prod.snd).zip [actor,first,second]
  let bound ← (bindConditionObservations plan keys).toOption
  return scope.and (bound.evaluate facts)
#guard [Edition.enactedinitial,.amendedlater].all fun e => states.all fun scope => states.all fun a => states.all fun b => states.all fun c =>
  assess scope a b c e == some (scope.and (a.and (b.or c)))
#guard (show Option Bool from do
  let db ← registry48
  let s ← (db.atEdition (fixture.key `reward) .enactedinitial).toOption
  let (p,ks) ← sourceDemands s actualCase
  let facts := (ks.map Prod.snd).zip [.established,.undetermined,.established]
  let bound ← (bindConditionObservations p ks).toOption
  guard (bound.evaluate facts == .established)
  let wrong := fid "sharedCase.other"
  return [{actualCase with actor := wrong},{actualCase with event := wrong},{actualCase with person := wrong}].all fun c =>
    (sourceDemands s c).any (fun (plan,keys) =>
      (bindConditionObservations plan keys).toOption.any (fun bound => bound.evaluate facts == .undetermined))).getD false
#guard [UD.DepRel.nmod,.obj,.amod].all fun role => (show Option Bool from do
  let db ← registry48
  let s ← (db.atEdition (fixture.key `reward) .enactedinitial).toOption
  let h ← field s `reward.volunteer
  let bad ← selectedEdit s (fun i row => if i == h.id then {row with grammar := {row.grammar with dependency := some role}} else row)
  let selected ← (bad.atEdition (fixture.key `reward) .enactedinitial).toOption
  return (sourceDemands selected actualCase).isNone).getD false
#guard (show Option Bool from do
  let db ← registry48
  let s ← (db.atEdition (fixture.key `reward) .enactedinitial).toOption
  let member ← field s `reward.worker
  let group ← field s `reward.recipients
  let [connector] := (group.children.getD []).filter (fun c => c.node.row.grammar.category == .lex .CCONJ) | none
  let badFirst ← selectedEdit s (fun i row => if i == member.id then {row with grammar := {row.grammar with dependency := some .conj}} else row)
  let badExtra ← selectedEdit s (fun i row => if i == connector.id then {row with grammar := {row.grammar with category := .lex .NOUN,dependency := some .conj}} else row)
  let a ← (badFirst.atEdition (fixture.key `reward) .enactedinitial).toOption
  let b ← (badExtra.atEdition (fixture.key `reward) .enactedinitial).toOption
  return (sourceDemands a actualCase).isNone && (sourceDemands b actualCase).isNone).getD false

end NativeSharedSubjectCase


namespace NativeObliqueConditionGeometry
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel NativeNominalConditionStatic
open AuthoringFixtureSupport (field atPath)
edition_family for registered "native-oblique-condition" titled "Native oblique conditions" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S handling source 1 "1" model rule := handling.duty
    | ADP .adjunction .obl
      | ADP "For ", { explanation := "The actual oblique trigger." }
      | NOUN .obl
        | NOUN .any as forms condition
          | NOUN "petitions" => model petition : ObjectId := ⟨"fixture.oblique.petition"⟩ => { explanation := "First actual submission." }
          | CCONJ " or "
          | NOUN "reports" .conj => model report : ObjectId := ⟨"fixture.oblique.report"⟩ => { explanation := "Second actual submission." }
    | PUNCT ", "
    | NOUN .nsubj condition
      | NOUN "agencies" => model agency : ObjectId := ⟨"fixture.oblique.agency"⟩ => { explanation := "Responsible legal subject." }
    | VERB
      | AUX " must " .aux => model duty : NKind := .duty => { explanation := "Duty, independently of its performance." }
      | VERB "review" => model review : ObjectId := ⟨"fixture.oblique.review"⟩ => { explanation := "Separate actual action." }
    | PUNCT "."

private def obliqueRegistry := archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
  (fun k _ => if k == fixture.key `handling then some (1,"1",1,"For petitions or reports, agencies must review.") else none)
private def obliquePlan {db : Registry Edition} {key : ProvisionId} (s : Selected db key) : Option (CompiledCondition Facts × List (Lean.Name × FactKey Nat)) := do
  let root ← (query s `handling).toOption
  let (plan,rows) ← root.conditionInputs.toOption
  let oblique ← root.cursor.role .obl
  let (_,complement) ← oblique.adposition .obl
  let forms ← field s `handling.forms
  let group ← forms.projectedGroup
  let petition ← field s `handling.petition
  let report ← field s `handling.report
  let agency ← field s `handling.agency
  let subject ← root.cursor.role .nsubj
  let action ← field s `handling.review
  guard (complement.node.start ≤ forms.id && forms.id ≤ complement.id &&
    group.members.map (·.id) == [petition.id,report.id] && (← subject.nominalHead.toOption).id == agency.id &&
    rows.map (·.binding.id) == [petition.id,report.id,agency.id] && action.node.row.input.isNone &&
    petition.objectId.toOption == some (fid "oblique.petition") && report.objectId.toOption == some (fid "oblique.report") &&
    agency.objectId.toOption == some (fid "oblique.agency"))
  let demands ← rows.mapM fun row => do
    let actual ← row.binding.objectId.toOption
    return (row.name,(⟨s.record.site,row.binding.id,1,.state (fid "oblique.case") actual⟩ : FactKey Nat))
  return (plan,demands)
#guard [Edition.enactedinitial,.amendedlater].all fun e => (show Option Bool from do
  let db ← obliqueRegistry
  let s ← (db.atEdition (fixture.key `handling) e).toOption
  let (p,keys) ← obliquePlan s
  let bound ← (bindConditionObservations p keys).toOption
  return s.record.site.source.provision.edition == (if e == .enactedinitial then "initial" else "later") &&
    states.all fun a => states.all fun b => states.all fun c =>
      bound.evaluate ((keys.map Prod.snd).zip [b,c,a]) == a.and (b.or c)).getD false
#guard [Edition.enactedinitial,.amendedlater].all fun e => (show Option Bool from do
  let db ← obliqueRegistry
  let s ← (db.atEdition (fixture.key `handling) e).toOption
  let root ← (query s `handling).toOption
  let oblique ← root.cursor.role .obl
  let (_,complement) ← oblique.adposition .obl
  let bad ← selectedEdit s (fun i row => if i == complement.id then {row with grammar := {row.grammar with dependency := some .obj}} else row)
  let selected ← (bad.atEdition (fixture.key `handling) e).toOption
  return (obliquePlan selected).isNone).getD false

end NativeObliqueConditionGeometry


namespace NativeRootConditionGeometry
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel NativeNominalConditionStatic
open AuthoringFixtureSupport (field atPath)
edition_family for registered "native-root-condition" titled "Native root predicate conditions" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S prohibition source 1 "1"
    | NOUN "Rules" .nsubj => model regulation : ObjectId := ⟨"fixture.root.regulation"⟩ => { explanation := "Actual legal subject." }
    | VERB condition conflict
      | AUX " must not " .aux => model kind : NKind := .prohibition => { explanation := "Prohibition, not an adverse fact by itself." }
      | VERB "conflict" => model conflict : ObjectId := ⟨"fixture.root.conflict"⟩ => { explanation := "Actual independent prohibited occurrence." }
      | ADP .adjunction .obl
        | ADP " with ", { explanation := "The actual comparison standard." }
        | NOUN "law" .obl => model standard : ObjectId := ⟨"fixture.root.standard"⟩ => { explanation := "Actual standard." }
    | PUNCT "."
  | S unrelated source 1 "2"
    | NOUN "Rules" .nsubj => model regulation : ObjectId := prohibition.regulation => { explanation := "Same subject identity." }
    | VERB
      | VERB "conflict" => model other : ObjectId := prohibition.conflict => { explanation := "Same action identity without a condition." }
      | NOUN " law" .obj => model otherStandard : ObjectId := prohibition.standard => { explanation := "Different attachment." }
    | PUNCT "."

private def rootRegistry := archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
  (fun k _ => if k == fixture.key `prohibition then some (1,"1",1,"Rules must not conflict with law.")
    else if k == fixture.key `unrelated then some (1,"2",2,"Rulesconflict law.") else none)
private def rootDemand {db : Registry Edition} {key : ProvisionId} (s : Selected db key) : Option (CompiledCondition Facts × FactKey Nat) := do
  let root ← (query s `prohibition).toOption
  let (plan,inputs) ← root.conditionInputs.toOption
  let [input] := inputs | none
  let verb ← field s `prohibition.conflict
  let demand ← (input.owner.clauseObservationDemand (1 : Nat)).toOption
  let .clauseObservation source _ _ none := demand.role | none
  let actor ← source.subject
  let [oblique] := source.obliques | none
  let [standard] := oblique.members | none
  let actual ← field s `prohibition.standard
  let modal ← field s `prohibition.kind
  guard (source.object.isNone && modal.modality == some .prohibition && input.binding.id == verb.id &&
    source.predicate.occurrence == verb.id && source.predicate.identity == some (fid "root.conflict") &&
    actor.identity == fid "root.regulation" && actual.id == standard.occurrence && standard.identity == .object (fid "root.standard") &&
    plan.inputs == [`prohibition.conflict])
  return (plan,demand)
#guard [Edition.enactedinitial,.amendedlater].all fun e => (show Option Bool from do
  let db ← rootRegistry
  let s ← (db.atEdition (fixture.key `prohibition) e).toOption
  let (p,k) ← rootDemand s
  let bound ← (bindConditionObservations p [(`prohibition.conflict,k)]).toOption
  return states.all fun scope => states.all fun status => scope.and (bound.evaluate [(k,status)]) == scope.and status).getD false
#guard (show Option Bool from do
  let db ← rootRegistry
  let selected ← (db.atEdition (fixture.key `unrelated) .enactedinitial).toOption
  let other ← field selected `unrelated.other
  let root ← (query selected `unrelated).toOption
  return other.node.row.input.isNone && (interpret root).toOption.isNone).getD false
#guard [Edition.enactedinitial,.amendedlater].all fun e => (show Option Bool from do
  let db ← rootRegistry
  let s ← (db.atEdition (fixture.key `prohibition) e).toOption
  let root ← (query s `prohibition).toOption
  let verb ← field s `prohibition.conflict
  let (_,inputs) ← root.conditionInputs.toOption
  let [input] := inputs | none
  let oblique ← input.owner.role .obl
  let badRoot ← selectedEdit s (fun i row => if i == verb.id then {row with grammar := {row.grammar with dependency := some .obj}} else row)
  let badStandard ← selectedEdit s (fun i row => if i == oblique.id then {row with grammar := {row.grammar with dependency := some .obj}} else row)
  let a ← (badRoot.atEdition (fixture.key `prohibition) e).toOption
  let b ← (badStandard.atEdition (fixture.key `prohibition) e).toOption
  return (rootDemand a).isNone && (rootDemand b).isNone).getD false

end NativeRootConditionGeometry

namespace NativeQualifiedNominalGroup
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization NativeNominalConditionStatic
open AuthoringFixtureSupport (field atPath)

edition_family for registered "native-qualified-nominal-group" titled "Native qualified nominal group" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)

formalized_article fixture retained_from .enactedinitial where
  | S group source 1 "1"
    | NOUN as members
      | NOUN .adjunction .nmod
        , { description := "One owner distributed to actual governed members.", adjunctDistribution := .distributive }
        | NOUN "city" => model owner : ObjectId := ⟨"fixture.city"⟩ => { explanation := "Actual territorial modifier." }
        | PART "'s" .case
      | NOUN
        | NOUN "council" => model council : ObjectRef := (.category ⟨"fixture.organ-kind"⟩ ⟨"fixture.council"⟩) => { explanation := "First category-valued head." }
        | CCONJ "and"
        | NOUN "government" .conj => model government : ObjectRef := (.category ⟨"fixture.organ-kind"⟩ ⟨"fixture.government"⟩) => { explanation := "Second category-valued head." }
  | S single source 1 "2"
    | NOUN as head
      | ADJ "public" .amod => model qualifier : ObjectId := ⟨"fixture.public"⟩ => { explanation := "Ordinary single-head qualification." }
      | NOUN "resource" => model resource : ObjectId := ⟨"fixture.resource"⟩ => { explanation := "Actual single head." }

private def groupRegistry := archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
  (fun k _ => if k == fixture.key `group then some (1,"1",1,"city'scouncilandgovernment")
    else if k == fixture.key `single then some (1,"2",2,"publicresource") else none)
#guard [Edition.enactedinitial,.amendedlater].all fun e => (show Option Bool from do
  let db ← groupRegistry
  let s ← (db.atEdition (fixture.key `group) e).toOption
  let host ← field s `group.members
  let rows ← host.nominalGroupReferenceQualifications.toOption
  let owner ← field s `group.owner
  let single ← (db.atEdition (fixture.key `single) e).toOption
  let h ← field single `single.head
  let singleRows ← h.nominalSelections.toOption
  guard (rows.length == 2 && host.nominalStructure.toOption.isNone && singleRows.length == 1 &&
    (← h.nominalHead.toOption).objectId.toOption == some (fid "resource") &&
    rows.map (·.head.identity) == [ObjectRef.category ⟨"fixture.organ-kind"⟩ ⟨"fixture.council"⟩,ObjectRef.category ⟨"fixture.organ-kind"⟩ ⟨"fixture.government"⟩] &&
    rows.all (fun row =>
      let owners := row.qualifiers.nominal.filter (·.relation == .nmod)
      owners.length == 1 && owners.all (fun edge => edge.member.occurrence == owner.id && edge.member.identity == ObjectRef.object (fid "city") && edge.governor == row.head.occurrence)))
  let government ← field s `group.government
  let bad ← selectedEdit s (fun i row => if i == government.id then {row with grammar := {row.grammar with dependency := some .obj}} else row)
  let changed ← (bad.atEdition (fixture.key `group) e).toOption
  let badHost ← field changed `group.members
  return badHost.nominalGroupReferenceQualifications.toOption.isNone).getD false

end NativeQualifiedNominalGroup

namespace NativeRetainedTermDiscovery
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization NativeNominalConditionStatic
open AuthoringFixtureSupport (field atPath)
edition_family for registered "native-retained-term-discovery" titled "Native retained term discovery" where
  enacted ("initial",20260101)
  amended ("later",20270101)

formalized_article fixture retained_from .enactedinitial where
  | S first source 1 "1"
    model rule
    | NOUN .nsubj through .enactedinitial condition initialHead export_term initialTerm
      | ADJ "licensed " .amod => model initialKind : ObjectId := ⟨"fixture.licensed"⟩ => { explanation := "Initial qualification." }
      | NOUN "provider " => model initialHead : ObjectId := ⟨"fixture.provider"⟩ => { explanation := "Actual initial subject." }
    | NOUN .nsubj retained_from .amendedlater condition laterHead export_term laterTerm
      | ADJ "registered " .amod => model laterKind : ObjectId := ⟨"fixture.registered"⟩ => { explanation := "Later qualification." }
      | NOUN "provider " => model laterHead := first.initialHead => { explanation := "Same head, separately selected occurrence." }
    | VERB
      | AUX "may " .aux => model modality : NKind := .right => { explanation := "Legal effect." }
      | VERB "inspect " => model action : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual action." }
      | NOUN "records" .obj => model object : ObjectId := ⟨"fixture.records"⟩ => { explanation := "Actual target." }
    | PUNCT "."
  | S second source 1 "2"
    | NOUN "licensed provider " through .enactedinitial use_term first.initialTerm
    | NOUN "registered provider " retained_from .amendedlater use_term first.laterTerm
    | VERB "exists"
    | PUNCT "."

private def retainedRegistry := archive [fixture] editionFamily.reference? [.enactedinitial,.amendedlater]
  (fun k e => if k == fixture.key `first then some (1,"1",1,if e == .enactedinitial then "licensed provider may inspect records." else "registered provider may inspect records.")
    else if k == fixture.key `second then some (1,"2",2,if e == .enactedinitial then "licensed provider exists." else "registered provider exists.") else none)
#guard [Edition.enactedinitial,.amendedlater].all fun e => (show Option Bool from do
  let db ← retainedRegistry
  let s ← (db.atEdition (fixture.key `second) e).toOption
  let cite ← atPath s [0]
  let [name] := cite.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let ref ← (cite.resolve name).toOption
  let (head,qs) ← ref.origin.nominalStructure.toOption
  return head.objectId.toOption == some (fid "provider") && qs.map (fun q => q.objectId.toOption) == [some (fid (if e == .enactedinitial then "licensed" else "registered"))] &&
    cite.spelling == (if e == .enactedinitial then "licensed provider " else "registered provider ") && cite.node.row.exports.isEmpty &&
    ref.target.edition == e && s.record.tree.rows.all (fun row => row.input.isNone && row.grammar.dependency != some .nsubj)).getD false

-- The old diagnostic rejected unresolved wrong-window references at authoring;
-- static readers must now select at the actual requested edition and reject.

formalized_article wrongWindow retained_from .enactedinitial where
  | S original source 1 "3"
    model rule
    | NOUN .nsubj through .enactedinitial condition head export_term term
      | ADJ "licensed " .amod => model modifier : ObjectId := ⟨"fixture.modifier"⟩ => { explanation := "Qualification." }
      | NOUN "provider " => model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Actual head." }
    | NOUN .nsubj retained_from .amendedlater condition replacement
      | NOUN "members " => model replacement : ObjectId := ⟨"fixture.members"⟩ => { explanation := "Later subject." }
    | VERB
      | AUX "may " .aux => model modality : NKind := .right => { explanation := "Legal effect." }
      | VERB "inspect " => model action : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual action." }
      | NOUN "records" .obj => model object : ObjectId := ⟨"fixture.records"⟩ => { explanation := "Actual target." }
  | S wrong source 1 "4"
    | NOUN "licensed provider " retained_from .amendedlater use_term original.term
    | VERB "exists"

-- Repeating the very same source window along the ancestor path is not
-- a distinct legal version. The selected term keeps both typed words.
formalized_article repeatedWindow retained_from .enactedinitial where
  | S nested source 1 "5"
    | NOUN through .enactedinitial
      | NOUN through .enactedinitial export_term nestedTerm
        | ADJ "qualified " .amod => model nestedKind : ObjectId := ⟨"fixture.qualified"⟩ => { explanation := "Actual attribute." }
        | NOUN "actor " => model nestedHead : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Actual head." }
    | VERB "acts"
  | S reused source 1 "6"
    | NOUN "qualified actor " through .enactedinitial use_term nested.nestedTerm
    | VERB "acts"

private def wrongWindowRejected := (show Option Bool from do
  let db ← archive [wrongWindow] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k e => if k == wrongWindow.key `original then some (1,"3",3,if e == .enactedinitial then "licensed provider may inspect records" else "members may inspect records")
      else if k == wrongWindow.key `wrong then some (1,"4",4,if e == .enactedinitial then "exists" else "licensed provider exists") else none)
  let s ← (db.atEdition (wrongWindow.key `wrong) .amendedlater).toOption
  let cite ← atPath s [0]
  let [name] := cite.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  return (cite.resolve name).toOption.isNone).getD false
#guard wrongWindowRejected
private def repeatedCheck := (show Option Bool from do
  let db ← archive [repeatedWindow] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k e => if k == repeatedWindow.key `nested then some (1,"5",5,if e == .enactedinitial then "qualified actor acts" else "acts")
      else if k == repeatedWindow.key `reused then some (1,"6",6,if e == .enactedinitial then "qualified actor acts" else "acts") else none)
  let first ← (db.atEdition (repeatedWindow.key `reused) .enactedinitial).toOption
  let later ← (db.atEdition (repeatedWindow.key `reused) .amendedlater).toOption
  let cite ← atPath first [0]
  let [name] := cite.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let ref ← (cite.resolve name).toOption
  let (head,qs) ← ref.origin.nominalStructure.toOption
  return head.objectId.toOption == some (fid "actor") && qs.map (fun q => q.objectId.toOption) == [some (fid "qualified")] &&
    later.record.tree.rows.all (fun row => row.grammar.references.all (fun link => match link with | .exported _ => false | _ => true))).getD false
#guard repeatedCheck

-- The static reader can evaluate the exact intersection of retained windows.
-- An earlier conservative authoring rejection becomes a positive selected
-- initial citation and an explicit absence in the later edition.
formalized_article unprovenIntersection retained_from .enactedinitial where
  | S nestedIntersection source 1 "7"
    | NOUN through .amendedlater
      | NOUN through .enactedinitial export_term intersectionTerm
        | ADJ "qualified " .amod => model intersectionKind : ObjectId := ⟨"fixture.qualified"⟩ => { explanation := "Actual attribute." }
        | NOUN "actor " => model intersectionHead : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Actual head." }
    | VERB "acts"
  | S reusedIntersection source 1 "8"
    | NOUN "qualified actor " through .enactedinitial use_term nestedIntersection.intersectionTerm
    | VERB "acts"

#guard (show Option Bool from do
  let db ← archive [unprovenIntersection] editionFamily.reference? [.enactedinitial,.amendedlater]
    (fun k e => if k == unprovenIntersection.key `nestedIntersection then some (1,"7",7,if e == .enactedinitial then "qualified actor acts" else "acts")
      else if k == unprovenIntersection.key `reusedIntersection then some (1,"8",8,if e == .enactedinitial then "qualified actor acts" else "acts") else none)
  let first ← (db.atEdition (unprovenIntersection.key `reusedIntersection) .enactedinitial).toOption
  let later ← (db.atEdition (unprovenIntersection.key `reusedIntersection) .amendedlater).toOption
  let cite ← atPath first [0]
  let [name] := cite.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let ref ← (cite.resolve name).toOption
  let (head,qs) ← ref.origin.nominalStructure.toOption
  return head.objectId.toOption == some (fid "actor") && qs.map (fun q => q.objectId.toOption) == [some (fid "qualified")] &&
    later.record.tree.rows.all (fun row => row.grammar.references.all (fun link => match link with | .exported _ => false | _ => true))).getD false

end NativeRetainedTermDiscovery


namespace NativeQualifiedNominalHeadConditions
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel NativeNominalConditionStatic
open AuthoringFixtureSupport (field atPath)
edition_family for registered "native-qualified-nominal-head-conditions" titled "Qualified nominal head conditions" where
  enacted ("initial",20260101)
  amended ("later",20270101)

formalized_article fixture retained_from .enactedinitial where
  | S protection source 1 "1" model rule := protection.kind
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN condition holder
          | NOUN "citizen" => model holder : ObjectId := ⟨"fixture.qualifier.holder"⟩ => { explanation := "Actual qualifying holder." }
        | PART "'s", { explanation := "The head is qualified by the actual holder." }
      | ADJ .amod condition lawful
        | ADJ " lawful " => model lawful : ObjectId := ⟨"fixture.qualifier.lawful"⟩ => { explanation := "An additional actual qualification." }
      | NOUN "housing " .compound => model ordinary : ObjectId := ⟨"fixture.qualifier.ordinary"⟩ => { explanation := "An ordinary compound; no independent condition." }
      | NOUN condition residence
        | NOUN "residence" => model residence : ObjectId := ⟨"fixture.qualifier.residence"⟩ => { explanation := "The actual protected head needs its own factual evidence." }
    | VERB
      | AUX " must " .aux => model kind : NKind := .duty => { explanation := "Duty." }
      | VERB "be protected" => model act : ObjectId := ⟨"fixture.qualifier.protect"⟩ => { explanation := "The normative conduct, not another condition." }
    | PUNCT "."

private def qualifiedRegistry (a : Static.Article Edition Label Bindings) := archive [a] editionFamily.reference? [.enactedinitial,.amendedlater]
  (fun k _ => if k == a.key `protection then some (1,"1",1,"citizen's lawful housing residence must be protected.")
    else if k == a.key `wrong then some (2,"1",1,"citizen'sresidence must be protected") else none)
#guard [Edition.enactedinitial,.amendedlater].all fun e => (show Option Bool from do
  let db ← qualifiedRegistry fixture
  let s ← (db.atEdition (fixture.key `protection) e).toOption
  let root ← (query s `protection).toOption
  let (plan,inputs) ← root.conditionInputs.toOption
  let holder ← field s `protection.holder
  let lawful ← field s `protection.lawful
  let residence ← field s `protection.residence
  let ordinary ← field s `protection.ordinary
  let subject ← root.cursor.role .nsubj
  let (head,_) ← subject.nominalStructure.toOption
  let keys := [`protection.holder,`protection.lawful,`protection.residence]
  guard (head.id == residence.id && ordinary.node.row.input.isNone && inputs.map (·.binding.id) == [holder.id,lawful.id,residence.id] && plan.inputs == keys)
  let demands ← inputs.mapM fun row => do
    let actual ← row.binding.objectId.toOption
    return (row.name,(⟨s.record.site,row.binding.id,0,.state (fid "qualifier.case") actual⟩ : FactKey Nat))
  let bound ← (bindConditionObservations plan demands).toOption
  return states.all fun a => states.all fun b => states.all fun c =>
    bound.evaluate ((demands.map Prod.snd).zip [a,b,c]) == (a.and b).and c).getD false

-- A nominal argument in the wrong role is not another condition operand.
formalized_article wrongFixture retained_from .enactedinitial where
  | S wrong source 2 "1" model rule := wrong.kind
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN condition holder
          | NOUN "citizen" => model holder : ObjectId := ⟨"fixture.wrong.holder"⟩ => { explanation := "The literal legal source is retained in this malformed-role fixture." }
        | PART "'s"
      | NOUN .obj condition residence
        | NOUN "residence" => model residence : ObjectId := ⟨"fixture.wrong.residence"⟩ => { explanation := "The literal legal source is retained in this malformed-role fixture." }
    | VERB
      | AUX " must " .aux => model kind : NKind := .duty => { explanation := "The literal legal source is retained in this malformed-role fixture." }
      | VERB "be protected" => model act : ObjectId := ⟨"fixture.wrong.protect"⟩ => { explanation := "The literal legal source is retained in this malformed-role fixture." }

#guard (show Option Bool from do
  let db ← qualifiedRegistry wrongFixture
  let s ← (db.atEdition (wrongFixture.key `wrong) .enactedinitial).toOption
  let root ← (query s `wrong).toOption
  let subject ← root.cursor.role .nsubj
  return subject.nominalStructure.toOption.isNone).getD false

end NativeQualifiedNominalHeadConditions


namespace SharedFiniteClauseCondition
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
open AuthoringFixtureSupport
edition_family for registered "fixture.shared-finite-clauses" titled "Shared clause scope" where
  enacted ("initial",20260101)

formalized_article sample retained_from .enactedinitial where
  | S exampleScope source 1 "1"
    | S as outerGroup
      | ADP .adjunction .advcl as common
        | ADP "during" as sharedMarker
        | NOUN "period" .obl => model period : ObjectId := ⟨"fixture.period"⟩
        , { adjunctDistribution := .distributive }
      | PUNCT "," .punct
      | S as leftClause
        | NOUN "A" .nsubj => model leftActor : ObjectId := ⟨"fixture.A"⟩
        | VERB
          | AUX "must" .aux => model leftMode : NKind := .duty
          | VERB "open" => model openAction : ObjectId := ⟨"fixture.open"⟩
          | NOUN "door" .obj => model door : ObjectId := ⟨"fixture.door"⟩
      | PUNCT ";"
      | S .conj as rightClause
        | NOUN "B" .nsubj => model rightActor : ObjectId := ⟨"fixture.B"⟩
        | VERB
          | AUX "may" .aux => model rightMode : NKind := .permission
          | ADP .adjunction .advmod as basisPhrase
            | ADP "according to" as basisMarker, { relationSlot := .participant ⟨"role.basis"⟩ }
            | NOUN .obl condition need
              | ADJ "actual" .amod => model actualQualifier : ObjectId := ⟨"fixture.actual"⟩
              | NOUN "need" => model need : ObjectId := ⟨"fixture.need"⟩
          | VERB "close" => model closeAction : ObjectId := ⟨"fixture.close"⟩
          | NOUN "window" .obj => model window : ObjectId := ⟨"fixture.window"⟩
    | PUNCT "."

private def check : Option Bool := do
  let key := sample.key `exampleScope
  let db ← AuthoringFixtureSupport.singleArchive [sample] editionFamily.reference?
    [.enactedinitial] key "duringperiod,Amustopendoor;Bmayaccording toactualneedclosewindow."
  let s ← (db.atEdition key .enactedinitial).toOption
  let group ← field s `exampleScope.outerGroup
  let common ← field s `exampleScope.common
  let left ← field s `exampleScope.openAction
  let right ← field s `exampleScope.closeAction
  let a ← field s `exampleScope.leftActor
  let b ← field s `exampleScope.rightActor
  let door ← field s `exampleScope.door
  let window ← field s `exampleScope.window
  let rightClause ← field s `exampleScope.rightClause
  let [_,punct,_,_,_] ← group.children | none
  let l ← (left.predicateContentFor none).toOption
  let r ← (right.predicateContentFor none).toOption
  guard (l.distributed.map (·.id) == [common.id] && r.distributed.map (·.id) == [common.id] &&
    l.subject.map (·.id) == some a.id && r.subject.map (·.id) == some b.id &&
    l.object.map (·.id) == some door.id && r.object.map (·.id) == some window.id &&
    l.modal.bind Cursor.modality == some .duty && r.modal.bind Cursor.modality == some .permission)
  -- A local adverbial basis belongs only to its actual governing branch.
  let basis ← field s `exampleScope.basisPhrase
  let basisMarker ← field s `exampleScope.basisMarker
  let sharedMarker ← field s `exampleScope.sharedMarker
  let need ← field s `exampleScope.need
  let actual ← field s `exampleScope.actualQualifier
  let event : DatedOccurrenceKey Nat := ⟨oid "case",1⟩
  let actor := oid "B"
  let demand ← (r.circumstantialBasisDemand event actor).toOption
  let .qualifiedCondition person action target qualifications := demand.role | none
  guard (r.roleNodes.any (·.id == basis.id) && !l.roleNodes.any (·.id == basis.id) &&
    !(r.distributed.any (·.id == basis.id)) && person == actor &&
    action.occurrence == right.id && action.identity == some (oid "close") &&
    target.occurrence == need.id && target.identity == oid "need" &&
    qualifications.any (fun q => q.member.occurrence == actual.id &&
      q.member.identity == oid "actual") &&
    (l.circumstantialBasisDemand event actor).toOption.isNone)
  let other ← (r.circumstantialBasisDemand {event with instant := 2} actor).toOption
  let otherPerson ← (r.circumstantialBasisDemand event (oid "A")).toOption
  guard (demand.read [(demand,.established)] == .established &&
    demand.read [(demand,.negated)] == .negated && demand.read [] == .undetermined &&
    [other,otherPerson].all (fun key => demand.read [(key,.established)] == .undetermined))
  let absent ← selectedEdit s (fun i row => if i == basisMarker.id then
    {row with grammar.slot := none} else row)
  let missing ← (absent.atEdition key .enactedinitial).toOption
  let word ← field missing `exampleScope.closeAction
  let value ← (word.predicateContentFor none).toOption
  guard (value.circumstantialBasisDemand event actor).toOption.isNone
  -- Two distinct marked source roles must conflict, not choose a first row.
  let duplicate ← selectedEdit s (fun i row => if i == sharedMarker.id then
    {row with grammar.slot := some (.participant ⟨"role.basis"⟩)} else row)
  let competing ← (duplicate.atEdition key .enactedinitial).toOption
  let word ← field competing `exampleScope.closeAction
  let value ← (word.predicateContentFor none).toOption
  let conflict : Bool := match value.circumstantialBasisDemand event actor with
    | .error .conflict => true
    | _ => false
  guard conflict
  -- Collective or unresolved scope is not a condition of either member.
  for distribution in [AdjunctDistribution.collective,.unresolved] do
    let changed ← selectedEdit s (fun i row => if i == common.id then
      {row with grammar.distribution := distribution} else row)
    let bad ← (changed.atEdition key .enactedinitial).toOption
    for name in [`exampleScope.openAction,`exampleScope.closeAction] do
      let word ← field bad name
      let value ← (word.predicateContentFor none).toOption
      guard value.distributed.isEmpty
  -- A malformed purported coordination or unbound prefix punctuation
  -- cannot make this condition authoritative on either sibling.
  for target in [punct.id,rightClause.id] do
    let changed ← selectedEdit s (fun i row => if i == target then
      {row with grammar.dependency := none} else row)
    let bad ← (changed.atEdition key .enactedinitial).toOption
    let word ← field bad `exampleScope.openAction
    guard ((word.predicateContentFor none).toOption.isNone)
  return true

#guard check == some true
end SharedFiniteClauseCondition

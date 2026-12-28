import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeMixedConditionInputs
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "native-mixed-condition-inputs" titled "Native mixed condition inputs" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S prohibition source 1 "1" model rule := prohibition.kind
    | NOUN .nsubj
      | NOUN .any as categories condition
        | NOUN "Rules" => model first : ObjectId := ⟨"fixture.mixed.first"⟩ => { explanation := "First eligible kind." }
        | CCONJ " or "
        | NOUN "orders" .conj => model second : ObjectId := ⟨"fixture.mixed.second"⟩ => { explanation := "Second eligible kind." }
    | VERB condition conflict
      | AUX " must not " .aux => model kind : NKind := .prohibition => { explanation := "Prohibition." }
      | VERB "conflict" => model conflict : ObjectId := ⟨"fixture.mixed.conflict"⟩ => { explanation := "Actual independent prohibited occurrence." }
      | ADP .adjunction .obl
        | ADP " with ", { explanation := "The actual comparison standard." }
        | NOUN "law" .obl => model standard : ObjectId := ⟨"fixture.mixed.standard"⟩ => { explanation := "Actual standard." }
    | PUNCT "."
  | S multiple source 1 "2"
    | NOUN .nsubj
      | NOUN .any as holders condition
        | NOUN "A" => model holderA : ObjectId := ⟨"fixture.mixed.A"⟩ => { explanation := "First subject kind." }
        | CCONJ " or "
        | NOUN "B" .conj => model holderB : ObjectId := ⟨"fixture.mixed.B"⟩ => { explanation := "Second subject kind." }
    | VERB
      | VERB "uses " => model action : ObjectId := ⟨"fixture.mixed.use"⟩ => { explanation := "Actual action." }
      | NOUN .obj
        | NOUN .any as targets condition
          | NOUN "A" => model targetA : ObjectId := multiple.holderA => { explanation := "Same object identity, different actual role." }
          | CCONJ " or "
          | NOUN "C" .conj => model targetC : ObjectId := ⟨"fixture.mixed.C"⟩ => { explanation := "Another target kind." }
      | ADP .adjunction .obl
        | ADP " in ", { explanation := "An independently observed oblique." }
        | NOUN .obl
          | NOUN .any as contexts condition
            | NOUN "D" => model contextD : ObjectId := ⟨"fixture.mixed.D"⟩ => { explanation := "First context." }
            | CCONJ " or "
            | NOUN "E" .conj => model contextE : ObjectId := ⟨"fixture.mixed.E"⟩ => { explanation := "Second context." }
    | PUNCT "."

private def states := [FactStatus.established,.negated,.undetermined]
private def observe (first second clash : FactStatus) : SourceConditionEvidence := ⟨fun source =>
  match source.role, source.content with
  | .root, .predicate frame =>
    if frame.headSource == source.binding.source &&
      frame.predicate == some prohibition.conflict &&
      frame.membersAt? .obl == some [prohibition.standard] then clash else .undetermined
  | .nsubj, _ =>
    if source.binding.value == prohibition.first then first
    else if source.binding.value == prohibition.second then second else .undetermined
  | _, _ => .undetermined⟩

-- The actual generated rule has a typed classification function and an
-- independent local fact. The case reader supplies no synthetic positional
-- subject or predicate list; the selected native grouping determines them.
#guard [Edition.enactedinitial,Edition.amendedlater].all fun edition =>
  (prohibition.rule.queryAt edition).any fun q =>
    q.hasSelectedProvision && q.tree.matchesReading q.reading &&
    states.all fun scope => states.all fun first => states.all fun second => states.all fun clash =>
      let expected := scope.and ((first.or second).and clash)
      let classify := fun key => if key == prohibition.first then first
        else if key == prohibition.second then second else .undetermined
      q.value.activeStatus (scope,classify,clash) == expected &&
      (q.evaluate (RuleCase.mk scope (observe first second clash))).toOption.any fun answer =>
        answer.candidate.expected == .prohibition && answer.status == expected

private def inputKey (tree : ClauseTree ReviewTypeBinding) (field : Lean.Name) : Option Lean.Name :=
  match tree.fieldOccurrence? field with
  | some (_,node) => node.value.cat.conditionInput
  | none => none

#guard
  let source := prohibition.rule.query.tree
  (do
    let first ← inputKey source ``prohibition.first
    let second ← inputKey source ``prohibition.second
    let clash ← inputKey source ``prohibition.conflict
    let correct := [(first,.established),(second,.undetermined),(clash,.negated)]
    let read := fun observations =>
      (ObservedConditionInput.fromObservations source observations : Option ((ObjectId → FactStatus) × FactStatus))
    let (classify,clashStatus) ← read correct
    return classify prohibition.first == .established && classify prohibition.second == .undetermined &&
      classify prohibition.standard == .undetermined && clashStatus == .negated &&
      (read [(first,.established),(clash,.negated)]).isNone &&
      (read [(second,.undetermined),(first,.established),(clash,.negated)]).isNone &&
      (read [(first,.established),(first,.negated),(clash,.negated)]).isNone &&
      (read [(clash,.negated),(first,.established),(second,.undetermined)]).isNone : Option Bool) == some true

-- Two distinct native groups can legally refer to the same object identity.
-- Group membership separates their independent observations, not object name.
#guard
  let source := multiple.syntax
  (do
    let hA ← inputKey source ``multiple.holderA
    let hB ← inputKey source ``multiple.holderB
    let tA ← inputKey source ``multiple.targetA
    let tC ← inputKey source ``multiple.targetC
    let (holder,target) ← (ObservedConditionInput.fromObservations source
      [(hA,.established),(hB,.negated),(tA,.undetermined),(tC,.established)] :
        Option ((ObjectId → FactStatus) × (ObjectId → FactStatus)))
    return holder multiple.holderA == .established && target multiple.holderA == .undetermined &&
      holder multiple.targetC == .undetermined && target multiple.holderB == .undetermined : Option Bool) == some true

-- One whole-plan object provider may legally observe distinct objects
-- across several native groups. A product with two map slots, however,
-- cannot accept that same third group's evidence as its second map. Three
-- typed map slots preserve the independently selected sources, including
-- the same A object in two different groups.
#guard
  let source := multiple.syntax
  (do
    let hA ← inputKey source ``multiple.holderA
    let hB ← inputKey source ``multiple.holderB
    let tA ← inputKey source ``multiple.targetA
    let tC ← inputKey source ``multiple.targetC
    let cD ← inputKey source ``multiple.contextD
    let cE ← inputKey source ``multiple.contextE
    let first := [(hA,.established),(hB,.negated)]
    let second := [(tA,.undetermined),(tC,.established)]
    let third := [(cD,.negated),(cE,.established)]
    let all := first ++ second ++ third
    let flat ← (ObservedConditionInput.fromObservations source (second ++ third) : Option (ObjectId → FactStatus))
    let (holder,target,context) ← (ObservedConditionInput.fromObservations source all :
      Option ((ObjectId → FactStatus) × ((ObjectId → FactStatus) × (ObjectId → FactStatus))))
    return flat multiple.targetA == .undetermined && flat multiple.targetC == .established &&
      flat multiple.contextD == .negated && flat multiple.contextE == .established &&
      holder multiple.holderA == .established && target multiple.holderA == .undetermined &&
      context multiple.contextD == .negated && context multiple.contextE == .established &&
      (ObservedConditionInput.fromObservations source all : Option ((ObjectId → FactStatus) × (ObjectId → FactStatus))).isNone : Option Bool) == some true

-- Removing the actual collection scope cannot be disguised by identical
-- text, condition keys or values and must reject the mixed typed input.
#guard [Edition.enactedinitial,Edition.amendedlater].all fun edition =>
  (prohibition.rule.queryAt edition).any fun q =>
    let changed : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
      let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
      if label.cat.conditionCollection then node.annotate (fun cat => { cat with conditionCollection := false }) else node
    changed.components.map (·.text) == q.tree.components.map (·.text) &&
      ({q with originCertificate := none, tree := changed}.evaluate
        (RuleCase.mk .established (observe .established .negated .established))).toOption.isNone
-- An edition-specific coordinator belongs to the matching actual condition
-- operand. The stable condition is not assigned a spurious conjunct role.
open Lean in
run_cmd do
  let env ← getEnv
  let parseLine := fun text => (Parser.runParserCategory env `articleIndentedLine text).toOption
  let parseWindow := fun text => (Parser.runParserCategory env `articleNodeWindow text).toOption
  let some old := parseLine "| VERB through .enactedinitial\n  | VERB \"qualify\"" | throwError "old condition syntax"
  let some stable := parseLine "| VERB\n  | VERB \"comply\"" | throwError "stable condition syntax"
  let some newer := parseLine "| VERB retained_from .amendedlater\n  | VERB \"qualify\"" | throwError "new condition syntax"
  let some separator := parseLine "| CCONJ \" and \" through .enactedinitial => { explanation := \"Historical connector.\" }" | throwError "coordinator syntax"
  let some newerSeparator := parseLine "| CCONJ \" and \" retained_from .amendedlater => { explanation := \"Later connector.\" }" | throwError "new coordinator syntax"
  let some window := parseWindow "through .enactedinitial" | throwError "old window syntax"
  let some nextWindow := parseWindow "retained_from .amendedlater" | throwError "new window syntax"
  let actual (left connector right : Syntax) : Array (TSyntax `articleIndentedLine) :=
    #[⟨left⟩, ⟨connector⟩, ⟨right⟩]
  unless windowedConditionCoordinator (actual old separator stable) #[true,false,true] 1 ⟨window⟩ &&
      windowedConditionCoordinator (actual stable separator old) #[true,false,true] 1 ⟨window⟩ &&
      windowedConditionCoordinator (actual newer newerSeparator stable) #[true,false,true] 1 ⟨nextWindow⟩ &&
      !windowedConditionCoordinator (actual newer separator stable) #[true,false,true] 1 ⟨window⟩ &&
      !windowedConditionCoordinator (actual stable separator stable) #[true,false,true] 1 ⟨window⟩ &&
      !windowedConditionCoordinator (actual old separator stable) #[true,false,false] 1 ⟨window⟩ do
    throwError "a retained connective must match its actual adjacent condition operands"

-- A shared nominal choice supplies its entire actual logical plan to
-- each separately governed native norm. No collection projection name
-- or synthetic condition identity is needed to express that subject.
formalized_article sharedConditionFixture retained_from .enactedinitial where
  | S groupedSubject source 5 "1"
    | NOUN .nsubj
      | NOUN .any condition
        | NOUN "authority" => model authority : ObjectId := ⟨"fixture.shared.authority"⟩ => { explanation := "First possible actor class." }
        | CCONJ " or "
        | NOUN "person" .conj => model person : ObjectId := ⟨"fixture.shared.person"⟩ => { explanation := "Other possible actor class." }
    | VERB
      | VERB model prohibition
        | AUX " must not " .aux => model ban : NKind := .prohibition => { explanation := "Prohibition." }
        | VERB "force " => model force : ObjectId := ⟨"fixture.shared.force"⟩ => { explanation := "Actual governing predicate." }
        | NOUN "citizens" .obj => model citizens : ObjectId := ⟨"fixture.shared.citizens"⟩ => { explanation := "Actual target." }
      | PUNCT ", "
      | VERB .conj model duty
        | AUX "must " .aux => model requirement : NKind := .duty => { explanation := "Duty." }
        | VERB "protect " => model protect : ObjectId := ⟨"fixture.shared.protect"⟩ => { explanation := "Different governing predicate, same subject." }
        | NOUN "citizens" .obj => model protectees := groupedSubject.citizens => { explanation := "Same target, different source occurrence." }
    | PUNCT "."
  | S separatePredicates source 5 "2"
    | NOUN .nsubj condition holder
      | NOUN "holders" => model holder : ObjectId := ⟨"fixture.shared.holder"⟩ => { explanation := "Actual shared holder." }
    | VERB model firstRule
      | AUX " may " .aux => model firstKind : NKind := .permission => { explanation := "First independent legal predicate." }
      | VERB "read " => model read : ObjectId := ⟨"fixture.shared.read"⟩ => { explanation := "Actual action." }
      | NOUN "documents" .obj => model documents : ObjectId := ⟨"fixture.shared.documents"⟩ => { explanation := "Actual target." }
    | PUNCT "; "
    | VERB model secondRule
      | AUX "must " .aux => model secondKind : NKind := .duty => { explanation := "Second independent legal predicate." }
      | VERB "preserve " => model preserve : ObjectId := ⟨"fixture.shared.preserve"⟩ => { explanation := "Actual action." }
      | NOUN "documents" .obj => model preserved := separatePredicates.documents => { explanation := "Actual target of this action." }
    | PUNCT "."

  | S allSubject source 5 "3"
    | NOUN .nsubj
      | NOUN .all condition
        | NOUN "inspectors" => model inspectors : ObjectId := ⟨"fixture.shared.inspectors"⟩ => { explanation := "First required capacity." }
        | PUNCT ", "
        | NOUN "directors" .conj => model directors : ObjectId := ⟨"fixture.shared.directors"⟩ => { explanation := "Second required capacity." }
        | CCONJ " and "
        | NOUN "auditors" .conj => model auditors : ObjectId := ⟨"fixture.shared.auditors"⟩ => { explanation := "Third required capacity." }
    | VERB model firstRule
      | AUX " may " .aux => model firstKind : NKind := .permission => { explanation := "First independent norm." }
      | VERB "inspect " => model inspect : ObjectId := ⟨"fixture.shared.inspect"⟩ => { explanation := "Actual action." }
      | NOUN .obj condition item
        | NOUN "records" => model item : ObjectId := ⟨"fixture.shared.records"⟩ => { explanation := "Independent actual object requirement." }
    | PUNCT "; "
    | VERB model secondRule
      | AUX "must " .aux => model secondKind : NKind := .duty => { explanation := "Second independent norm." }
      | VERB "preserve " => model preserve : ObjectId := ⟨"fixture.shared.save"⟩ => { explanation := "Actual action." }
      | NOUN "records" .obj => model retained := allSubject.item => { explanation := "Target of this independent action." }
    | PUNCT "."

private def groupedSubjectEvidence (a p : FactStatus) : SourceConditionEvidence :=
  ⟨fun source => if source.role == .nsubj && source.binding.value == groupedSubject.authority then a
    else if source.role == .nsubj && source.binding.value == groupedSubject.person then p else .undetermined⟩

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (groupedSubject.prohibition.queryAt edition).any (fun query =>
    query.value.effect.governing.predicate == some groupedSubject.force &&
    states.all (fun a => states.all (fun p =>
      (query.evaluate (RuleCase.mk .established (groupedSubjectEvidence a p))).toOption.any fun answer =>
        answer.status == a.or p && answer.subject.any (fun (_, selected) => selected == .group)))) &&
  (groupedSubject.duty.queryAt edition).any (fun query =>
    query.value.effect.governing.predicate == some groupedSubject.protect &&
    states.all (fun a => states.all (fun p =>
      (query.evaluate (RuleCase.mk .established (groupedSubjectEvidence a p))).toOption.any fun answer =>
        answer.status == a.or p && answer.subject.any (fun (_, selected) => selected == .group))))
#guard (groupedSubject.prohibition.queryAt .enactedinitial).any fun query =>
  let wrong : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``groupedSubject.person then node.withDependency .obj else node
  query.tree.components.map (·.text) == wrong.components.map (·.text) &&
    ({query with tree := wrong, originCertificate := none}.evaluate
      (RuleCase.mk .established (groupedSubjectEvidence .established .negated))).toOption.isNone
#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (separatePredicates.firstRule.queryAt edition).any (fun query =>
    query.value.effect.governing.predicate == some separatePredicates.read &&
    (query.evaluate (RuleCase.mk .established (fun _ : ObjectId => FactStatus.established))).toOption.any
      (fun answer => answer.status == .established)) &&
  (separatePredicates.secondRule.queryAt edition).any (fun query =>
    query.value.effect.governing.predicate == some separatePredicates.preserve &&
    (query.evaluate (RuleCase.mk .established (fun _ : ObjectId => FactStatus.undetermined))).toOption.any
      (fun answer => answer.status == .undetermined))


private def allSubjectEvidence (a b c itemStatus : FactStatus) : SourceConditionEvidence :=
  ⟨fun source => if source.role == .nsubj then
    if source.binding.value == allSubject.inspectors then a
    else if source.binding.value == allSubject.directors then b
    else if source.binding.value == allSubject.auditors then c else .undetermined
    else if source.role == .obj && source.binding.value == allSubject.item then itemStatus else .undetermined⟩

-- All three actual shared inputs occur before the itemStatus typed operand.
-- Every three-valued combination is checked against independently applied norms.
#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (allSubject.firstRule.queryAt edition).any (fun query =>
    query.value.effect.governing.predicate == some allSubject.inspect &&
    (do
      let aKey ← inputKey query.tree ``allSubject.inspectors
      let bKey ← inputKey query.tree ``allSubject.directors
      let cKey ← inputKey query.tree ``allSubject.auditors
      let localKey ← inputKey query.tree ``allSubject.item
      return states.all fun scope => states.all fun a => states.all fun b => states.all fun c =>
        states.all fun itemStatus =>
          (query.evaluate (RuleCase.mk scope (allSubjectEvidence a b c itemStatus))).toOption.any fun answer =>
            answer.status == scope.and (((a.and b).and c).and itemStatus) &&
            answer.observations == [(aKey,a),(bKey,b),(cKey,c),(localKey,itemStatus)]) == some true) &&
  (allSubject.secondRule.queryAt edition).any (fun query =>
    query.value.effect.governing.predicate == some allSubject.preserve &&
    states.all fun a => states.all fun b => states.all fun c =>
      (query.evaluate (RuleCase.mk .established (allSubjectEvidence a b c .negated))).toOption.any fun answer =>
        answer.status == (a.and b).and c && answer.observations.length == 3)

-- A concrete positional binding must identify exactly the selected itemStatus
-- input, after the full structurally proven shared group. A plausible key
-- that occurs on the real subject is not a valid itemStatus positional key.
#guard (allSubject.firstRule.queryAt .enactedinitial).any fun query =>
  (do
    let aKey ← inputKey query.tree ``allSubject.inspectors
    let bKey ← inputKey query.tree ``allSubject.directors
    let cKey ← inputKey query.tree ``allSubject.auditors
    let localKey ← inputKey query.tree ``allSubject.item
    let good := ConditionEvidence.withSubject (ConditionEvidence.single localKey (id : FactStatus → FactStatus))
    let wrong := ConditionEvidence.withSubject (ConditionEvidence.single aKey (id : FactStatus → FactStatus))
    let .ok (_,_,plan) := query.tree.prepareConditions good ``allSubject.firstRule | none
    return plan.inputs == [aKey,bKey,cKey,localKey] &&
      (query.tree.prepareConditions wrong ``allSubject.firstRule).toOption.isNone : Option Bool) == some true

-- Mere relabelling of a single subject as a group cannot forge the source plan.
#guard (separatePredicates.firstRule.queryAt .enactedinitial).any fun query =>
  let wrong : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``separatePredicates.firstRule then node.withConditionSubject .group else node
  ({query with tree := wrong, originCertificate := none}.evaluate
    (RuleCase.mk .established (fun _ : ObjectId => FactStatus.established))).toOption.isNone

-- A same-quotation object annotation cannot lend its observation a
-- different independently governed role.
#guard (allSubject.firstRule.queryAt .enactedinitial).any fun query =>
  let wrong : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .nsubj then node.withDependency .obj else node
  query.tree.components.map (·.text) == wrong.components.map (·.text) &&
    ({query with tree := wrong, originCertificate := none}.evaluate
      (RuleCase.mk .established (allSubjectEvidence .established .established .established .established))).toOption.isNone

end NativeMixedConditionInputs


open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization

namespace ObservedGeometryChecks
private def a : Lean.Name := .mkSimple "a"
private def b : Lean.Name := .mkSimple "b"
private def left : ObjectId := ⟨"geometry.left"⟩
private def right : ObjectId := ⟨"geometry.right"⟩
private def scalar : List GornAddress × List ConditionOperandGeometry :=
  ([], [(a, some left, []), (b, some right, [])])

-- Missing and duplicate are structural failures even if supplied unknown.
#guard (resolveConditionGeometry scalar [(a,FactStatus.undetermined),(a,.established)]).isNone
#guard (resolveConditionGeometry scalar [(Lean.Name.mkSimple "absent",FactStatus.undetermined)]).isNone
#guard (resolveConditionGeometry ([],[(a,some left,[]),(a,some right,[])])
  [(a,FactStatus.undetermined)]).isNone

-- Independent arbitrary actual values, including unknown, survive slot decoding.
#guard (resolveConditionGeometry scalar [(a,FactStatus.undetermined),(b,.negated)] >>= fun bindings =>
  observedConditionSlotsOfBindings bindings >>= ObservedConditionInput.fromSlots false) ==
  (some (.undetermined,.negated) : Option (FactStatus × FactStatus))

-- Shared group preserves complete source order; partial or reordered invalid.
private def shared : GornAddress := ⟨[0]⟩
private def collection : List GornAddress × List ConditionOperandGeometry :=
  ([shared],[(a,some left,[shared]),(b,some right,[shared])])
#guard (resolveConditionGeometry collection [(a,FactStatus.undetermined)]).isNone
#guard (resolveConditionGeometry collection [(b,FactStatus.established),(a,.negated)]).isNone
#guard (resolveConditionGeometry collection [(a,FactStatus.undetermined),(b,.negated)] >>= fun bindings =>
  observedConditionSlotsOfBindings bindings >>= ObservedConditionInput.fromSlots false).any
  (fun (read : ObjectId → FactStatus) => read left == .undetermined && read right == .negated)
end ObservedGeometryChecks

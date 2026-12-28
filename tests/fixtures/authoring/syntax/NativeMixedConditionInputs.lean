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

end NativeMixedConditionInputs

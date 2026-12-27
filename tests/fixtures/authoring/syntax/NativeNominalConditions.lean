import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeNominalConditions
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel

edition_family for registered "native-nominal-conditions" titled "Native nominal conditions" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)

formalized_article authorFixture retained_from .enactedinitial where
  | S phrase source 1 "1"
    | S model obligation := CnLaw.NKind.duty
      | NOUN condition head export_term qualifiedTerm as property : (PropertyAttribution ObjectId ObjectId)
        | ADJ "public" .amod => model qualifier : ObjectId := ⟨"fixture.qualifier"⟩ => { explanation := "Independent attribute." }
        | NOUN "resource" => model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Actual condition object." }
      | VERB "protect"
  | S standalone source 1 "2"
    | S
      | NOUN
        | NOUN condition head as property : (PropertyAttribution ObjectId ObjectId)
          | ADJ "qualified" .amod => model qualifier : ObjectId := ⟨"fixture.standaloneQualifier"⟩ => { explanation := "Independent qualification." }
          | NOUN "object" => model head : ObjectId := ⟨"fixture.standaloneHead"⟩ => { explanation := "Actual condition without an authored rule." }
    | S
      | NOUN "other" => model other : ObjectId := ⟨"fixture.other"⟩ => { explanation := "Independent clause." }
  | S compound source 1 "3"
    | NOUN export_term compoundTerm as property : (PropertyAttribution ObjectId ObjectId)
      | NOUN "household" .compound => model qualifier : ObjectId := ⟨"fixture.household"⟩ => { explanation := "Actual compound modifier." }
      | NOUN "practice" => model head : ObjectId := ⟨"fixture.practice"⟩ => { explanation := "Actual head." }

#guard phrase.property == ⟨phrase.head, phrase.qualifier⟩
#guard phrase.qualifiedTerm.exportedModel.value == phrase.property
#guard (phrase.syntax.conditionObjectAt? `head).any fun (path, object) =>
  path.toList == [0, 0, 1] && object == phrase.head
#guard [Organization.FactStatus.established, .negated, .undetermined].all fun status =>
  phrase.obligation.activeStatus (.established, status) == status
#guard (phrase.syntax.conditionObjectAt? `property).isNone
#guard (standalone.syntax.conditionObjectAt? `head).any fun (path, object) =>
  path.toList == [0, 0, 0, 1] && object == standalone.head
#guard [Organization.FactStatus.established, .negated, .undetermined].all fun status =>
  (standalone.syntax.compileBoundConditions
    (evidence := (inferInstance : ConditionEvidence (ObjectId → Organization.FactStatus)))
    (withinClauseOf := some ``standalone.head)).toOption.any fun plan =>
      plan.evaluate (fun obj => if obj == standalone.head then status else .undetermined) == status
#guard compound.property == ⟨compound.head, compound.qualifier⟩
#guard compound.compoundTerm.exportedModel.value == compound.property
#guard
  let tree : ClauseTree ReviewTypeBinding := phrase.syntax.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``phrase.qualifier then node.withDependency .obj else node
  (ClauseTree.nominalProjectFor? (Value := PropertyAttribution ObjectId ObjectId) tree ``phrase.property).isNone

/-- error: condition must name a unique operand within this scope -/
#guard_msgs in
formalized_article invalidFixture retained_from .enactedinitial where
  | S wrong source 1 "3"
    | NOUN condition missing as property : (PropertyAttribution ObjectId ObjectId)
      | ADJ "public" .amod => model qualifier : ObjectId := ⟨"fixture.qualifier"⟩ => { explanation := "Attribute." }
      | NOUN "resource" => model head : ObjectId := ⟨"fixture.head"⟩ => { explanation := "Actual head." }


-- An observed relative head and the independently named legal basis and
-- object use one condition plan. The enclosing noun is not an extra fact.
formalized_article relativeEvidence retained_from .enactedinitial where
  | S deprivation source 1 "4"
    | NOUN as affected : (List SourceNominalMember)
      | S .acl
        | ADP .adjunction condition basis
          | ADP "under", { explanation := "Applicable basis for this event." }
          | NOUN "law" => model basis : ObjectId := ⟨"fixture.basis"⟩ => { explanation := "Actual legal basis." }
        | AUX "was", { explanation := "Passive marker." }
        | VERB "deprived" => model event : ObjectId := ⟨"fixture.event"⟩ => { explanation := "Observed deprivation." }
        | NOUN .obj condition target
          | NOUN "licence" => model target : ObjectId := ⟨"fixture.licence"⟩ => { explanation := "Actual deprived object." }
        | PART "who", { explanation := "Relative marker." }
      | NOUN "person" => model patient : ObjectId := ⟨"fixture.patient"⟩ => { explanation := "Affected person." }

private def observations := [Organization.FactStatus.established, .negated, .undetermined]

#guard (deprivation.syntax.compilePredicates).toOption.any fun plan =>
  plan.inputs == [`basis,`event,`target] &&
    observations.all fun basis => observations.all fun event => observations.all fun target =>
      let read := fun key =>
        if key == deprivation.basis then basis else if key == deprivation.event then event
        else if key == deprivation.target then target else .undetermined
      plan.evaluate (read,read) == Organization.FactStatus.and basis
        (Organization.FactStatus.and event target)

#guard (deprivation.syntax.positionedSubtrees.filterMap fun (_, node) => do
  let key ← node.value.cat.conditionInput
  return (key, ← node.value.cat.conditionObject)) ==
    [(`basis,deprivation.basis),(`event,deprivation.event),(`target,deprivation.target)]

-- Same retained edition source and same spelling; a corrupted event
-- occurrence must fail closed instead of reading another condition.
#guard
  let changed : ClauseTree ReviewTypeBinding := deprivation.syntax.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    ClauseTree.annotate (fun c =>
      if c.conditionInput == some `event then
        { c with payloads := c.payloads.map fun binding =>
          if binding.declaration.any (fun d => c.ownsConditionDeclaration d) then
            { binding with identity := none } else binding }
      else c) node
  match changed.compilePredicates with | .error _ => true | .ok _ => false

-- A native relative operation with no explicit observed condition
-- operands remains a grammatical group, not a fabricated rule input.
formalized_article nativeRelative retained_from .enactedinitial where
  | S category source 1 "5"
    | NOUN as qualified : (List SourceNominalMember)
      | S .acl .not .all
        | ADV "not", { explanation := "Only the relative event is negated." }
        | VERB "registered" => model registration : ObjectId := ⟨"fixture.registration"⟩ => { explanation := "Actual event." }
      | NOUN "company" => model company : ObjectId := ⟨"fixture.company"⟩ => { explanation := "Qualified class." }

#guard category.syntax.positionedSubtrees.any (fun (_, node) =>
  node.value.cat.conditionGrouping == some (.not .all)) &&
    category.syntax.positionedSubtrees.all (fun (_, node) => node.value.cat.conditionInput.isNone) &&
    (match category.syntax.compilePredicates with | .error _ => true | .ok _ => false)

-- In a genuinely varying retained tree, an absent basis does not enter
-- the earlier condition plan, and the lexical head survives both editions.
formalized_article retainedRelative retained_from .enactedinitial source 1 where
  | S varying source "6" retained_from .enactedinitial through .enactedinitial
      source "6" retained_from .amendedlater
      ({ conclusion := "Affected people.", scopeNote := "Each edition retains its actual conditions.",
         value := some affected })
    | NOUN as affected : (List SourceNominalMember)
      | S .acl
        | ADP .adjunction retained_from .amendedlater condition legalBasis
          | ADP "under", { explanation := "Later explicit legal basis." }
          | NOUN "law" => model legalBasis : ObjectId := ⟨"fixture.retainedBasis"⟩ => { explanation := "Applicable later." }
        | VERB "deprived" => model action : ObjectId := ⟨"fixture.retainedAct"⟩ => { explanation := "Actual event." }
        | NOUN .obj condition right
          | NOUN "licence" => model right : ObjectId := ⟨"fixture.retainedTarget"⟩ => { explanation := "Actual object." }
      | NOUN "person" => model who : ObjectId := ⟨"fixture.retainedParty"⟩ => { explanation := "Affected party." }

#guard [Edition.enactedinitial, .amendedlater].all fun edition =>
  (varying.retainedSyntax edition).join.any fun tree =>
    tree.compilePredicates.toOption.any fun plan =>
      plan.inputs == (if edition == .enactedinitial then [`action,`right]
        else [`legalBasis,`action,`right]) &&
      plan.evaluate ((fun _ => .established),(fun _ => .established)) == .established &&
      (let read := fun key => if key == varying.action then .negated else .established
       plan.evaluate (read,read)) == .negated

end NativeNominalConditions

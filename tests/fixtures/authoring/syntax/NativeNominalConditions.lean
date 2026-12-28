import CnLaw.Kernel.Syntax.Query.SourceQueries.Contracts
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

namespace NativeSharedSubjectCase
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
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

private def selection (scope actor first second : FactStatus) :
    SubjectRuleCase (ObjectId → FactStatus) :=
  { scope,
    subject := fun key => if key == reward.authority then actor else .undetermined,
    localFacts := fun key => if key == reward.worker then first
      else if key == reward.volunteer then second else .undetermined }

#guard [Edition.enactedinitial, Edition.amendedlater].all fun edition =>
  (reward.rule.queryAt edition).any fun q =>
    [FactStatus.established,.negated,.undetermined].all fun actor =>
      [FactStatus.established,.negated,.undetermined].all fun first =>
        [FactStatus.established,.negated,.undetermined].all fun second =>
          (q.evaluate (selection .established actor first second)).toOption.any fun result =>
            result.status == actor.and (first.or second) &&
              result.status == reward.rule.activeStatus (.established,
                (selection .established actor first second).subject,
                (selection .established actor first second).localFacts)

private def observation (actor event person : ObjectId) :
    SubjectRuleCase (ObjectId → FactStatus) :=
  { scope := .established,
    subject := fun key =>
      if key == reward.authority && actor == ⟨"fixture.sharedCase.actualActor"⟩ then .established
      else .undetermined,
    localFacts := fun key =>
      if event == ⟨"fixture.sharedCase.actualEvent"⟩ && person == ⟨"fixture.sharedCase.actualPerson"⟩ &&
        key == reward.volunteer then .established else .undetermined }

#guard
  let actor : ObjectId := ⟨"fixture.sharedCase.actualActor"⟩
  let event : ObjectId := ⟨"fixture.sharedCase.actualEvent"⟩
  let person : ObjectId := ⟨"fixture.sharedCase.actualPerson"⟩
  let wrong : ObjectId := ⟨"fixture.sharedCase.other"⟩
  let status := fun a e p =>
    (reward.rule.query.evaluate (observation a e p)).toOption.map (·.status)
  status actor event person == some .established &&
    status wrong event person == some .undetermined &&
    status actor wrong person == some .undetermined &&
    status actor event wrong == some .undetermined

#guard [FactStatus.negated,.undetermined].all fun scope =>
  (reward.rule.query.evaluate (selection scope .established .established .established)).toOption.any
    (fun result => result.status == scope)
#guard [UD.DepRel.nmod,.obj,.amod].all fun role =>
  let q := reward.rule.query
  let wrong : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``reward.volunteer then node.withDependency role else node
  q.tree.components.map (·.text) == wrong.components.map (·.text) &&
    ({q with originCertificate := none, tree := wrong}.evaluate
      (selection .established .established .established .established)).toOption.isNone

#guard
  let q := reward.rule.query
  let rejects := fun (wrong : ClauseTree ReviewTypeBinding) =>
    q.tree.components.map (·.text) == wrong.components.map (·.text) &&
      ({q with originCertificate := none, tree := wrong}.evaluate
        (selection .established .established .established .established)).toOption.isNone
  let wrongFirst : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``reward.worker then node.withDependency .conj else node
  let extra : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.linguistic == some (.lex .CCONJ) then
      ClauseTree.annotate (fun cat => { cat with
        linguistic := some (.lex .NOUN)
        dependency := some .conj }) node
    else node
  rejects wrongFirst && rejects extra
end NativeSharedSubjectCase


namespace NativeObliqueConditionGeometry
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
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

private def actualRole (tree : ClauseTree ReviewTypeBinding) (field : Lean.Name)
    (role : UD.DepRel) (object : ObjectId) : Bool :=
  (tree.fieldOccurrence? field).any fun occurrence =>
    (occurrence.2.value.cat.conditionInput.bind tree.conditionSource?).any fun source =>
      source.role == role && source.binding.source == occurrence.1 && source.binding.value == object

#guard [Edition.enactedinitial,Edition.amendedlater].all fun edition =>
  (handling.rule.queryAt edition).any fun q =>
    q.hasSelectedProvision && q.tree.matchesReading q.reading &&
    q.reading.source.provision.edition == (if edition == .enactedinitial then "initial" else "later") &&
    actualRole q.tree ``handling.agency .nsubj handling.agency &&
    actualRole q.tree ``handling.petition .obl handling.petition &&
    actualRole q.tree ``handling.report .obl handling.report &&
    (q.tree.fieldOccurrence? ``handling.review).any (fun occurrence => occurrence.2.value.cat.conditionInput.isNone) &&
    [FactStatus.established,.negated,.undetermined].all fun actor =>
      [FactStatus.established,.negated,.undetermined].all fun first =>
        [FactStatus.established,.negated,.undetermined].all fun second =>
          let observe := fun (role : UD.DepRel) (object : ObjectId) =>
            if role == .nsubj && object == handling.agency then actor
            else if role == .obl && object == handling.petition then first
            else if role == .obl && object == handling.report then second
            else .undetermined
          let expected := actor.and (first.or second)
          let bySource : SourceConditionEvidence := ⟨fun source => observe source.role source.binding.value⟩
          let byRole : RoleConditionEvidence := ⟨observe⟩
          (q.evaluate (RuleCase.mk .established bySource)).toOption.any (·.status == expected) &&
          (q.evaluate (RuleCase.mk .established byRole)).toOption.any (·.status == expected)

-- The nominal complement inside an oblique is not an independent direct
-- object of the surrounding clause. Same text and legal object cannot hide
-- that wrong dependency, and neither factual adapter can accept it.
#guard [Edition.enactedinitial,Edition.amendedlater].all fun edition =>
  (handling.rule.queryAt edition).any fun q =>
    let wrong : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
      let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
      if label.cat.linguistic == some (.lex .NOUN) && label.cat.dependency == some .obl then
        node.withDependency .obj else node
    let candidate := {q with originCertificate := none, tree := wrong}
    q.tree.components.map (·.text) == wrong.components.map (·.text) &&
      (candidate.evaluate (RuleCase.mk .established (SourceConditionEvidence.mk fun _ => .established))).toOption.isNone &&
      (candidate.evaluate (RuleCase.mk .established (RoleConditionEvidence.mk fun _ _ => .established))).toOption.isNone
end NativeObliqueConditionGeometry


namespace NativeRootConditionGeometry
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "native-root-condition" titled "Native root predicate conditions" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S prohibition source 1 "1" model rule := prohibition.kind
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

private def observe (status : FactStatus) : SourceConditionEvidence := ⟨fun source =>
  match source.role, source.content with
  | .root, .predicate frame =>
    if frame.headSource == source.binding.source &&
      frame.predicate == some prohibition.conflict &&
      frame.membersAt? .nsubj == some [prohibition.regulation] &&
      frame.membersAt? .obl == some [prohibition.standard] then status else .undetermined
  | _, _ => .undetermined⟩

#guard [Edition.enactedinitial,Edition.amendedlater].all fun edition =>
  (prohibition.rule.queryAt edition).any fun q =>
    q.hasSelectedProvision && q.tree.matchesReading q.reading &&
    (q.tree.fieldOccurrence? ``prohibition.conflict).any (fun occurrence =>
      (occurrence.2.value.cat.conditionInput.bind q.tree.conditionSource?).any fun source =>
        source.role == .root && source.binding.source == occurrence.1 &&
        source.binding.value == prohibition.conflict &&
        (match source.content with
         | .predicate frame => frame.membersAt? .obl == some [prohibition.standard]
         | _ => false)) &&
    [FactStatus.established,.negated,.undetermined].all fun scope =>
      [FactStatus.established,.negated,.undetermined].all fun status =>
        (q.evaluate (RuleCase.mk scope (observe status))).toOption.any fun result =>
          result.candidate.expected == .prohibition && result.status == scope.and status

#guard (unrelated.syntax.fieldOccurrence? ``unrelated.other).any fun occurrence =>
  occurrence.2.value.cat.conditionInput.isNone &&
  (unrelated.syntax.conditionSource? ``unrelated.other).isNone

-- The root predicate cannot be reassigned as the direct object while
-- keeping the same condition and quotation. The real comparison standard
-- also cannot be replaced by an identically worded direct object.
#guard [Edition.enactedinitial,Edition.amendedlater].all fun edition =>
  (prohibition.rule.queryAt edition).any fun q =>
    let wrongRoot : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
      let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
      if label.cat.fields.contains ``prohibition.conflict then node.withDependency .obj else node
    let wrongStandard : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
      let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
      if label.cat.linguistic == some (.lex .ADP) && label.cat.dependency == some .obl then
        node.withDependency .obj else node
    q.tree.components.map (·.text) == wrongRoot.components.map (·.text) &&
    q.tree.components.map (·.text) == wrongStandard.components.map (·.text) &&
    ({q with originCertificate := none, tree := wrongRoot}.evaluate (RuleCase.mk .established (observe .established))).toOption.isNone &&
    !(({q with originCertificate := none, tree := wrongStandard}.evaluate (RuleCase.mk .established (observe .established))).toOption.any (fun (result : ConditionalConclusion NKind) => result.status == FactStatus.established))
end NativeRootConditionGeometry

namespace NativeQualifiedNominalGroup
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel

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

-- Both source groups are generated by the same untyped 'as' syntax.
-- The concrete single frame does not pretend the group has one object.
#guard group.members.length == 2
#guard (single.head : SourceNominalFrame).head == single.resource
#guard (group.syntax.nominalFrameFor? ``group.members).isNone
#guard (single.syntax.nominalMembersFor? ``single.head).any (fun members => members.length == 1)

#guard [Edition.enactedinitial, .amendedlater].all fun edition =>
  (fixture.nativeSourcesAt edition).any fun source =>
    (source.tree.nominalProjectFor? (Value := List SourceNominalMember) ``group.members).any fun members =>
      members.length == 2 &&
      members.filterMap (fun member => member.headBinding.bind (·.reference?)) == [group.council, group.government] &&
      members.all (fun member =>
        member.headBinding.any fun head =>
          (member.ownersAtChecked head .nmod).toOption.any fun owners =>
            owners.map (·.value) == [some group.owner])

-- Identical text cannot hide an erroneous member argument.
#guard
  let changed : ClauseTree ReviewTypeBinding := group.syntax.fold fun label children =>
    let row : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``group.government then row.withDependency .obj else row
  group.syntax.components.map (·.text) == changed.components.map (·.text) &&
    (changed.nominalProjectFor? (Value := List SourceNominalMember) ``group.members).isNone

end NativeQualifiedNominalGroup

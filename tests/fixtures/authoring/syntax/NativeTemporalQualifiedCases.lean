import CnLaw.Kernel.Syntax.Query.SourceQueries.QualifiedCases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
namespace TemporalNominalReference
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "temporal-nominal-reference" titled "Actual temporal event and distinct referent" where
  enacted ("initial",20260101)
formalized_article fixture retained_from .enactedinitial where
  | S conduct source 1 "1" model restraint
    | NOUN .nsubj
      | ADJ "licensed" .amod => model licensed : ObjectId := ⟨"fixture.licensed"⟩ => { explanation := "Independent holder qualification." }
      | NOUN "operator" => model operator : ObjectId := ⟨"fixture.operator"⟩ => { explanation := "Actual holder category." }
    | ADP .adjunction .obl
      | ADP "during", { explanation := "Actual temporal adposition." }
      | NOUN .obl
        | NOUN "time" => model timing : PredicativeNominalContent := .duringEvent => { explanation := "Actual event bounds applicability." }
        | VERB .adjunction .acl
          | VERB "using" => model useAction : ObjectId := ⟨"fixture.use"⟩ => { explanation := "Actual temporal action." }
          | NOUN .obj
            | NOUN "permit" => model permit : ObjectId := ⟨"fixture.permit"⟩ => { explanation := "First type." }
            | CCONJ "or"
            | NOUN "license" .conj => model license : ObjectId := ⟨"fixture.license"⟩ => { explanation := "Second type." }
    | VERB
      | AUX "must not" .aux => model banKind : NKind := .prohibition => { explanation := "Actual prohibition." }
      | VERB "harm" => model harm : ObjectId := ⟨"fixture.harm"⟩ => { explanation := "Actual harm." }
      | NOUN .obj
        | NOUN
          | NOUN .adjunction .nmod
            | NOUN "state" => model state : ObjectId := ⟨"fixture.state"⟩ => { explanation := "First owner." }
            | CCONJ "and"
            | NOUN "community" .conj => model community : ObjectId := ⟨"fixture.community"⟩ => { explanation := "Second owner." }
          | NOUN "interests" => model interests : ObjectId := ⟨"fixture.interests"⟩ => { explanation := "One target with two owner occurrences." }
        | CCONJ "and"
        | NOUN .conj
          | NOUN .adjunction .nmod
            | NOUN
              | DET "other" .det => model distinct : ReferentConstraint := (.distinctFromDependency .nsubj) => { explanation := "Different from this actual grammatical subject." }
              | NOUN "operators" => model otherOperator := conduct.operator => { explanation := "Same category, independently selected referent." }
            , { description := "Applies to each protected right.", adjunctDistribution := .distributive }
          | NOUN
            | ADJ .adjunction .amod
              | ADJ "lawful" => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Separate qualifier." }
              , { description := "Applies to each protected right.", adjunctDistribution := .distributive }
            | NOUN
              | NOUN "rights" => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "First private target." }
              | CCONJ "and"
              | NOUN "freedoms" .conj => model freedoms : ObjectId := ⟨"fixture.freedoms"⟩ => { explanation := "Second private target." }

#guard conduct.restraint.predicate == some conduct.harm && conduct.restraint.modality? == some .prohibition
#guard (conduct.syntax.normativeFrameFor? ``conduct.restraint).any (fun n =>
  n.positions.map (·.modality.value) == [.prohibition] &&
  n.temporalPremises.length == 1 && n.temporalPremises.all (fun p =>
    p.source.declaration == ``conduct.timing && p.contents.map (·.predicate) == [some conduct.useAction] &&
    p.contents.all (fun f => f.membersAt? .obj == some [conduct.permit,conduct.license])))
#guard (conduct.restraint.argumentAt? .obj).any (fun a =>
  a.nominalFrames.map (·.head) == [conduct.interests,conduct.rights,conduct.freedoms] &&
  a.nominalFrames.all (fun f =>
    if f.head == conduct.interests then
      f.qualifications.map (·.modifier.value) == [conduct.state,conduct.community] && f.meanings.isEmpty
    else f.qualifications.map (fun q => (q.role,q.modifier.value)) == [(.amod,conduct.lawful),(.nmod,conduct.otherOperator)] &&
      f.meanings.any (fun m => m.role == .det && m.governed.value == conduct.otherOperator &&
        m.modifier.meaning == some (.referentConstraint (.distinctFromDependency .nsubj)))))
-- Old unconditioned contract must not bypass the actual event premise.
#guard
  let facts : NormativeMemberCase QualifiedNominalEvidence :=
    ⟨.established, ⟨⟨"fixture.person"⟩,fun _ _ => .established,fun _ _ _ => .established⟩,
      .dependency .obj,fun _ _ _ => .established⟩
  (conduct.restraint.query.evaluate facts).toOption.isNone

private def agent : ObjectId := ⟨"fixture.agent"⟩
private def victim : ObjectId := ⟨"fixture.victim"⟩
private def other : ObjectId := ⟨"fixture.other"⟩
private def caseFacts (kind target owner person : ObjectId) (scope event identity lawful injury : FactStatus)
    (inSameEvent : Bool := true) : ScopedQualifiedMemberCase where
  scope := scope
  holder := ⟨agent, fun _ _ => .undetermined, fun p a q =>
    if p == agent && a == conduct.operator && q == conduct.licensed then identity else .undetermined⟩
  temporal := some fun _ => some ⟨.dependency .obj,kind,fun p f m =>
    if inSameEvent && p.source.declaration == ``conduct.timing && f.predicate == some conduct.useAction &&
      m.value == some kind then event else .undetermined⟩
  memberRole := .obj
  qualifierRole := .nmod
  referent edge := if edge.modifier.value == conduct.otherOperator then some person else some edge.modifier.value
  identity _ edge actual := if edge.modifier.value == conduct.otherOperator then
      (if actual == victim || actual == agent then .established else .undetermined)
    else FactStatus.ofBool (actual == edge.modifier.value)
  qualification _ q actual := if q.modifier.value == conduct.lawful && actual == victim then lawful else .undetermined
  reference _ := none
  observe modality content edge actual :=
    if inSameEvent && modality.value == .prohibition && content.predicate == some conduct.harm &&
      edge.governed.value == target && actual == owner then injury else .undetermined

private def statuses : List FactStatus := [.established,.negated,.undetermined]
#guard [conduct.permit,conduct.license].all fun kind =>
  statuses.all fun event => statuses.all fun legal => statuses.all fun injury =>
    (conduct.restraint.query.evaluate (caseFacts kind conduct.rights victim victim .established event .established legal injury)).toOption.any
      (fun (due, reports) => due == event &&
        reports.map (fun r => (r.edge.governed.value,r.edge.modifier.value,r.status)) ==
          [(conduct.interests,conduct.state,event.and .undetermined),
           (conduct.interests,conduct.community,event.and .undetermined),
           (conduct.rights,conduct.otherOperator,(event.and legal).and injury),
           (conduct.freedoms,conduct.otherOperator,(event.and legal).and .undetermined)])
#guard statuses.all fun event => statuses.all fun legal => statuses.all fun injury =>
  (conduct.restraint.query.evaluate (caseFacts conduct.permit conduct.interests conduct.state victim .established event .established legal injury)).toOption.any
    (fun (due,reports) => due == event && (reports.take 2).map (·.status) == [event.and injury,event.and .undetermined])
#guard (conduct.restraint.query.evaluate (caseFacts conduct.permit conduct.rights agent agent .established .established .established .established .established)).toOption.any
  (fun (_,reports) => (reports.drop 2).all (·.status == .negated))
#guard (conduct.restraint.query.evaluate (caseFacts other conduct.rights victim victim .established .established .established .established .established)).toOption.any
  (fun (due,reports) => due == .negated && reports.all (·.status == .negated))
#guard (conduct.restraint.query.evaluate (caseFacts conduct.permit conduct.rights victim victim .established .established .established .established .established false)).toOption.any
  (fun (due,reports) => due == .undetermined && reports.all (·.observation == .undetermined))
-- Alter the source meaning without changing its text; a stale source query
-- cannot continue to assert the original temporal or referential semantics.
#guard
  [``conduct.timing,``conduct.distinct].all fun key =>
    let original := conduct.syntax
    let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
      let updated := if label.cat.fields.contains key then
        match label with
        | .terminal cat tok => .terminal { cat with payloads := cat.payloads.map fun payload =>
            if payload.declaration == (some key) then { payload with meaning := none } else payload } tok
        | _ => label
      else label
      RoseTree.node updated children
    original.components.map (·.text) == changed.components.map (·.text) &&
      (({ conduct.restraint.query with originCertificate := none, tree := changed }).evaluate
        (caseFacts conduct.permit conduct.rights victim victim .established .established .established .established .established)).toOption.isNone
formalized_article multipleFixture retained_from .enactedinitial where
  | S multiple source 1 "1" model restraint
    | NOUN .nsubj
      | ADJ "licensed" .amod => model licensed : ObjectId := ⟨"fixture.licensed"⟩ => { explanation := "Independent holder qualification." }
      | NOUN "operator" => model operator : ObjectId := ⟨"fixture.operator"⟩ => { explanation := "Actual holder category." }
    | ADP .adjunction .obl
      | ADP "during", { explanation := "Actual temporal adposition." }
      | NOUN .obl
        | NOUN "time" => model timing : PredicativeNominalContent := .duringEvent => { explanation := "Actual event bounds applicability." }
        | VERB .adjunction .acl
          | VERB "using" => model useAction : ObjectId := ⟨"fixture.use"⟩ => { explanation := "Actual temporal action." }
          | NOUN .obj
            | NOUN "permit" => model permit : ObjectId := ⟨"fixture.permit"⟩ => { explanation := "First type." }
            | CCONJ "or"
            | NOUN "license" .conj => model license : ObjectId := ⟨"fixture.license"⟩ => { explanation := "Second type." }
    | ADP .adjunction .advmod
      | ADP "while", { explanation := "Independent temporal adposition." }
      | NOUN .obl
        | NOUN "time" => model secondTiming : PredicativeNominalContent := .duringEvent => { explanation := "Another actual event bounds applicability." }
        | VERB .adjunction .acl
          | VERB "using" => model secondAction : ObjectId := ⟨"fixture.use"⟩ => { explanation := "Same action identity, different occurrence." }
          | NOUN "permit" .obj => model secondPermit : ObjectId := ⟨"fixture.permit"⟩ => { explanation := "Same object identity, different occurrence." }
    | VERB
      | AUX "must not" .aux => model banKind : NKind := .prohibition => { explanation := "Actual prohibition." }
      | VERB "harm" => model harm : ObjectId := ⟨"fixture.harm"⟩ => { explanation := "Actual harm." }
      | NOUN .obj
        | NOUN
          | NOUN .adjunction .nmod
            | NOUN "state" => model state : ObjectId := ⟨"fixture.state"⟩ => { explanation := "First owner." }
            | CCONJ "and"
            | NOUN "community" .conj => model community : ObjectId := ⟨"fixture.community"⟩ => { explanation := "Second owner." }
          | NOUN "interests" => model interests : ObjectId := ⟨"fixture.interests"⟩ => { explanation := "One target with two owner occurrences." }
        | CCONJ "and"
        | NOUN .conj
          | NOUN .adjunction .nmod
            | NOUN
              | DET "other" .det => model distinct : ReferentConstraint := (.distinctFromDependency .nsubj) => { explanation := "Different from this actual grammatical subject." }
              | NOUN "operators" => model otherOperator := multiple.operator => { explanation := "Same category, independently selected referent." }
            , { description := "Applies to each protected right.", adjunctDistribution := .distributive }
          | NOUN
            | ADJ .adjunction .amod
              | ADJ "lawful" => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Separate qualifier." }
              , { description := "Applies to each protected right.", adjunctDistribution := .distributive }
            | NOUN
              | NOUN "rights" => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "First private target." }
              | CCONJ "and"
              | NOUN "freedoms" .conj => model freedoms : ObjectId := ⟨"fixture.freedoms"⟩ => { explanation := "Second private target." }

#guard (multiple.syntax.normativeFrameFor? ``multiple.restraint).any fun n =>
  n.temporalPremises.map (·.source.declaration) == [``multiple.timing, ``multiple.secondTiming] &&
  (n.temporalPremises.map (·.source.source)).eraseDups.length == 2

#guard statuses.all fun first => statuses.all fun second =>
  let facts := caseFacts conduct.permit conduct.rights victim victim .established .established .established .established .established
  let facts := { facts with temporal := some (fun p =>
    if p.source.declaration == ``multiple.timing then
      some (⟨.dependency .obj, multiple.permit, fun _ _ _ => first⟩ : TemporalNominalMemberEvidence)
    else if p.source.declaration == ``multiple.secondTiming then
      some (⟨.dependency .obj, multiple.permit, fun _ _ _ => second⟩ : TemporalNominalMemberEvidence)
    else none) }
  (multiple.restraint.query.evaluate facts).toOption.any fun (due, _) => due == first.and second

#guard
  let facts := caseFacts conduct.permit conduct.rights victim victim .established .established .established .established .established
  let facts := { facts with temporal := some (fun p =>
    if p.source.declaration == ``multiple.timing then
      some (⟨.dependency .obj, multiple.permit, fun _ _ _ => .established⟩ : TemporalNominalMemberEvidence)
    else none) }
  (multiple.restraint.query.evaluate facts).toOption.any fun (due, _) => due == .undetermined

end TemporalNominalReference


namespace NativePositiveReferentGroups
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel

edition_family for registered "positive-referent-groups" titled "Actual referential source groups" where
  enacted ("initial",20260101)
  amended ("later",20270101)

formalized_article referentFixture retained_from .enactedinitial where
  | S roleGroup source 1 "1"
    | NOUN .nsubj
      | NOUN "members" => model first : ObjectId := ⟨"fixture.same.identity"⟩ => { explanation := "First actual occurrence." }
      | CCONJ "and"
      | NOUN "members" .conj => model second : ObjectId := ⟨"fixture.same.identity"⟩ => { explanation := "Second actual occurrence." }
    | VERB
      | VERB "consult" => model consult : ObjectId := ⟨"fixture.consult"⟩ => { explanation := "Actual predicate." }
      | PRON "them" .obj =>
          model reference : ReferentConstraint := (.sameFromDependency .nsubj) =>
            { explanation := "Refers to the actual subject group, without equating its members." }
    | PUNCT "."
  | S explicitOne source 2 "1"
    | NOUN .nsubj
      , { description := "The actual source antecedent.", syntaxRef := some `actualOne }
      | NOUN "officer" => model officer : ObjectId := ⟨"fixture.officer"⟩ => { explanation := "One actual role." }
    | VERB
      | VERB "consults" => model consult : ObjectId := ⟨"fixture.consult.one"⟩ => { explanation := "Actual predicate." }
      | PRON "herself" .obj =>
          model reference : ReferentConstraint := (.sameFromSource `actualOne) =>
            { explanation := "The specified actual source occurrence." }
    | PUNCT "."
  | S nested source 3 "1"
    | NOUN .nsubj
      , { description := "Actual outer antecedent group.", syntaxRef := some `outerGroup }
      | NOUN "boards" => model board : ObjectId := ⟨"fixture.board"⟩ => { explanation := "First outer member." }
      | CCONJ "and"
      | NOUN "departments" .conj => model department : ObjectId := ⟨"fixture.department"⟩ => { explanation := "Second outer member." }
    | VERB
      | VERB "declare" => model declare : ObjectId := ⟨"fixture.declare"⟩ => { explanation := "Outer predicate." }
      | S .ccomp
        | PRON "they" .nsubj =>
            model reference : ReferentConstraint := (.sameFromSource `outerGroup) =>
              { explanation := "Explicit actual outer antecedent." }
        | VERB "act" => model act : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Dependent predicate." }
    | PUNCT "."
  | S foreign source 4 "1"
    | NOUN "person" .nsubj => model person : ObjectId := ⟨"fixture.person"⟩ => { explanation := "A separate subject." }
    | VERB
      | VERB "consults" => model consult : ObjectId := ⟨"fixture.consult.foreign"⟩ => { explanation := "Separate predicate." }
      | PRON "her" .obj =>
          model reference : ReferentConstraint := (.sameFromSource `actualOne) =>
            { explanation := "This endpoint is absent from this source." }
    | PUNCT "."
  | S future source 5 "1"
    | PRON "they" .nsubj =>
        model reference : ReferentConstraint := (.sameFromSource `laterGroup) =>
          { explanation := "Forward source reference, outside the current antecedent contract." }
    | VERB
      | VERB "consult" => model consult : ObjectId := ⟨"fixture.consult.future"⟩ => { explanation := "Actual predicate." }
      | NOUN .obj
        , { description := "A following, not preceding, source occurrence.", syntaxRef := some `laterGroup }
        | NOUN "boards" => model board : ObjectId := ⟨"fixture.board.future"⟩ => { explanation := "Following member." }
    | PUNCT "."
  | S sibling source 6 "1"
    | S as siblingFrames
      | S
        | NOUN .nsubj
          , { description := "First independent clause.", syntaxRef := some `sisterActor }
          | NOUN "board" => model board : ObjectId := ⟨"fixture.sister.board"⟩ => { explanation := "First clause subject." }
        | VERB "acts" => model act : ObjectId := ⟨"fixture.sister.act"⟩ => { explanation := "First predicate." }
      | PUNCT ";"
      | S .conj
        | NOUN "officer" .nsubj => model officer : ObjectId := ⟨"fixture.sister.officer"⟩ => { explanation := "Independent second subject." }
        | VERB
          | VERB "consults" => model consult : ObjectId := ⟨"fixture.sister.consult"⟩ => { explanation := "Second predicate." }
          | PRON "it" .obj =>
              model reference : ReferentConstraint := (.sameFromSource `sisterActor) =>
                { explanation := "Unrelated sister clause is not an implicit governing scope." }
    | PUNCT "."

private def source? (edition : Edition) (key : Lean.Name) : Option NativeSentenceSource := do
  let [source] := (referentFixture.nativeSourcesAt edition).filter
    (fun candidate => (candidate.tree.fieldOccurrence? key).isSome) | none
  return source

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  let actual := (source? edition ``roleGroup.reference).bind (·.referentGroupFor? ``roleGroup.reference)
  actual.any fun group =>
    group.members.map (·.value) == [some roleGroup.first,some roleGroup.second] &&
    roleGroup.first == roleGroup.second &&
    (group.members.map (·.source)).eraseDups.length == 2 &&
    group.nominal.length == 2 &&
    (group.observe (fun member => if member.declaration == ``roleGroup.first then .established else .undetermined)).map
      (·.status) == [.established,.undetermined]

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (source? edition ``explicitOne.reference).any fun source =>
    (source.referentGroupFor? ``explicitOne.reference).any fun group =>
      group.origin == source.reading.source && group.members.map (·.value) == [some explicitOne.officer] &&
      group.reference.source != group.antecedent

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  ((source? edition ``nested.reference).bind (·.referentGroupFor? ``nested.reference)).any fun group =>
    group.members.map (·.value) == [some nested.board,some nested.department] &&
    (group.members.map (·.source)).eraseDups.length == 2

#guard [``foreign.reference,``future.reference,``sibling.reference].all fun key =>
  (source? .amendedlater key).any (fun source => (source.referentGroupFor? key).isNone)

private def mutateOne (tree : ClauseTree ReviewTypeBinding) (mode : Nat) :
    ClauseTree ReviewTypeBinding := tree.fold fun label children =>
  let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
  let target := label.cat.note.any (fun note => note.syntaxRef == some `actualOne)
  let predicate := label.cat.fields.contains ``explicitOne.consult
  let reference := label.cat.fields.contains ``explicitOne.reference
  if target && (mode == 0 || mode == 2 || mode == 3) then node.annotate (fun category =>
    {category with note := category.note.map (fun note => {note with syntaxRef := none})})
  else if predicate && (mode == 1 || mode == 2) then
    node.annotate (fun category => {category with note := some {description := "Wrong or duplicate endpoint.", syntaxRef := some `actualOne}})
  else if reference && mode == 3 then
    node.annotate (fun category => {category with note := some {description := "Self-reference.", syntaxRef := some `actualOne}})
  else if reference && mode == 4 then
    node.annotate (fun category => {category with payloads := category.payloads.map (fun payload =>
      {payload with meaning := some (.referentConstraint (.sameFromDependency .iobj))})})
  else node

#guard [0,1,2,3,4].all fun mode => (source? .amendedlater ``explicitOne.reference).any fun source =>
  let wrong := mutateOne source.tree mode
  source.tree.components.map (·.text) == wrong.components.map (·.text) &&
    ({source with originCertificate := none, tree := wrong}.referentGroupFor? ``explicitOne.reference).isNone

#guard (source? .enactedinitial ``explicitOne.reference).any fun initial =>
  (source? .amendedlater ``explicitOne.reference).any fun later =>
    initial.reading.source.quotation == later.reading.source.quotation &&
    initial.reading.source.provision != later.reading.source.provision &&
    ({initial with reading := later.reading}.referentGroupFor? ``explicitOne.reference).isNone

-- Removing the actual dependency of the nested clause cannot preserve
-- the governing scope merely because all lexical words remain unchanged.
#guard (source? .amendedlater ``nested.reference).any fun source =>
  let wrong : ClauseTree ReviewTypeBinding := source.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .ccomp then node.withDependency .conj else node
  source.tree.components.map (·.text) == wrong.components.map (·.text) &&
    ({source with originCertificate := none, tree := wrong}.referentGroupFor? ``nested.reference).isNone

end NativePositiveReferentGroups

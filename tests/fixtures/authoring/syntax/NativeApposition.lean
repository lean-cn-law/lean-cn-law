import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeApposition
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Interpretation
edition_family for registered "native-apposition" titled "Independent apposition interpretation" where
  enacted ("initial", 20260101)
  amended ("later", 20270101)
formalized_article fixture retained_from .enactedinitial where
  | S identity source 1 "1"
    | NOUN as subject
      | PROPN "Office" => model office : ObjectId := ⟨"fixture.office"⟩ => { explanation := "Actual legal object." }
      | PUNCT ","
      | NOUN .appos
        | ADV "namely" .advmod => model appositionReading : AppositionReading := .identifies => { explanation := "Explicit identity interpretation." }
        | PROPN "Secretariat" => model otherName := identity.office => { explanation := "Same legal object, separate occurrence." }
    | VERB "acts" => model action : ObjectId := ⟨"fixture.acts"⟩ => { explanation := "Actual conduct." }
  | S forms source 2 "1"
    | NOUN as subject
      | NOUN "entity" => model entity : ObjectId := ⟨"fixture.entity"⟩ => { explanation := "Common category." }
      | PUNCT ","
      | NOUN .appos
        | ADV "including" .advmod => model appositionReading : AppositionReading := .specifies => { explanation := "Distinct forms, not identity." }
        | NOUN
          | NOUN
            | ADJ "public" .amod => model publicKind : ObjectId := ⟨"fixture.public"⟩ => { explanation := "Qualification only of first form." }
            | NOUN "agency" => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "First form." }
          | CCONJ "and"
          | NOUN .conj
            | ADJ "private" .amod => model privateKind : ObjectId := ⟨"fixture.private"⟩ => { explanation := "Qualification only of second form." }
            | NOUN "body" => model body : ObjectId := ⟨"fixture.body"⟩ => { explanation := "Second form." }
    | VERB "acts" => model action : ObjectId := ⟨"fixture.acts"⟩ => { explanation := "Actual conduct." }

  | S displaced source 3 "1"
    | PROPN "Board" .nsubj => model board : ObjectId := ⟨"fixture.board"⟩ => { explanation := "Actual institution." }
    | VERB
      | ADP .adjunction .obl
        | ADP "through"
        | NOUN .obl
          , { description := "Postposed specification of the actual oblique."
              syntaxRef := some `actualPersonnel
              confirmedApposition := some { supplement := `actualMembers, reading := .specifies } }
          | NOUN "officers" => model staff : ObjectId := ⟨"fixture.staff"⟩ => { explanation := "Actual personnel." }
      | VERB "acts" => model act : ObjectId := ⟨"fixture.displacedAction"⟩ => { explanation := "Actual conduct." }
      | PUNCT ":"
      | NOUN .appos
        , { description := "The postposed member list.", syntaxRef := some `actualMembers }
        | NOUN "chair" => model chair : ObjectId := ⟨"fixture.chair"⟩ => { explanation := "First actual member." }
        | CCONJ "and"
        | NOUN .conj
          | ADJ "deputy" .amod => model deputy : ObjectId := ⟨"fixture.deputy"⟩ => { explanation := "Only qualifies second member." }
          | NOUN "secretary" => model secretary : ObjectId := ⟨"fixture.secretary"⟩ => { explanation := "Second member." }
  | S displacedMarker source 4 "1"
    | NOUN .nsubj
      , { description := "Postposed description of the actual subject."
          syntaxRef := some `markerAnchor
          confirmedApposition := some {supplement := `markerTarget, reading := .specifies} }
      | NOUN "institution" => model institutionId : ObjectId := ⟨"fixture.institution"⟩ => { explanation := "Actual institution." }
    | VERB "acts" => model activity : ObjectId := ⟨"fixture.activity"⟩ => { explanation := "Actual action." }
    | PUNCT ":"
    | NOUN .appos
      , {description := "Explicit supplementary reading.", syntaxRef := some `markerTarget}
      | ADV "including" .advmod => model specification : AppositionReading := .specifies => { explanation := "Explicit specification." }
      | NOUN "agency" => model agencyId : ObjectId := ⟨"fixture.markerAgency"⟩ => { explanation := "Specific institution." }

#guard identity.subject.head == identity.office && identity.subject.qualifiers.isEmpty &&
  (identity.subject.query.evaluate AppositionCase.selected).toOption.any fun results =>
    results.length == 1 && results.all fun result =>
      result.reading == some .identifies && result.apposition.governor.value == identity.office &&
      result.apposition.supplement.head == identity.otherName &&
      result.apposition.governor.source != result.apposition.supplement.headBinding.source
#guard forms.subject.head == forms.entity && forms.subject.qualifiers.isEmpty &&
  (forms.subject.query.evaluate AppositionCase.selected).toOption.any (fun results =>
    results.map (fun result => (result.reading, result.apposition.supplement.head, result.apposition.supplement.qualifiers)) ==
      [(some .specifies, forms.agency, [forms.publicKind]), (some .specifies, forms.body, [forms.privateKind])])
#guard
  let query := identity.subject.query
  let changed : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``identity.appositionReading then
      node.annotate (fun cat => {cat with payloads := cat.payloads.map (fun binding => {binding with meaning := none})})
    else node
  query.tree.components.map (·.text) == changed.components.map (·.text) &&
    (changed.nominalFramesFor? ``identity.subject).any (fun frames =>
      match frames with
      | [fresh] => ({query with originCertificate := none, tree := changed, value := fresh}.evaluate AppositionCase.selected).toOption.any
          (fun (results : List InterpretedApposition) => results.length == 1 && results.all (fun result => result.reading.isNone))
      | _ => false)
#guard
  let query := forms.subject.query
  let wrong : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .appos then node.withDependency .conj else node
  query.tree.components.map (·.text) == wrong.components.map (·.text) &&
    ({query with originCertificate := none, tree := wrong}.evaluate AppositionCase.selected).toOption.isNone &&
    (match wrong.nominalFramesFor? ``forms.subject with
     | some [fresh] => ({query with originCertificate := none, tree := wrong, value := fresh}.evaluate AppositionCase.selected).toOption.all
        (fun (results : List InterpretedApposition) => results.isEmpty)
     | _ => true)
/-- All routes must project the same actual selected source graph. -/
private def checked (source : NativeSentenceSource) : Bool := Id.run do
  let some frame := source.nativeFrameFor? ``displaced.act | return false
  let some oblique := frame.argumentAt? .obl | return false
  let [actual] := oblique.nominalFrames | return false
  let some [anchored] := source.tree.nominalMembersAtSyntaxRef? `actualPersonnel | return false
  let some anchored := anchored.frame? | return false
  let some rows := actual.appositions? | return false
  let some (some interpretation) := source.tree.confirmedAppositionAt? actual.source | return false
  return actual == anchored && actual.head == displaced.staff &&
    frame.membersAt? .obl == some [displaced.staff] && (frame.argumentAt? .obj).isNone &&
    actual.qualifiers.isEmpty &&
    rows.map (fun row => row.supplement.head) == [displaced.chair, displaced.secretary] &&
    rows.map (fun row => row.supplement.qualifiers) == [[], [displaced.deputy]] &&
    rows.all (fun row => row.governor.source == actual.headBinding.source &&
      row.governor.source != row.supplement.headBinding.source &&
      row.attachment != actual.source) &&
    interpretation.reading == .specifies && rows.length == 2 &&
    rows.all (fun row => row.attachment == interpretation.supplement)

private def selected? (edition : Edition) : Option NativeSentenceSource :=
  (fixture.nativeSourcesAt edition).find? (fun source =>
    source.reading.source.provision.article == .ordinary 3)

#guard [Edition.enactedinitial, .amendedlater].all fun edition =>
  (selected? edition).any checked
#guard [Edition.enactedinitial, .amendedlater].all fun edition =>
  (selected? edition).any fun source =>
    let native := source.tree.nominalMembersAtSyntaxRef? `actualPersonnel
    native.isSome && checked source &&
      (source.tree.nominalMembersAtSyntaxRef? `missing).isNone

private def marked (tree : ClauseTree ReviewTypeBinding) (kind : Nat) :
    ClauseTree ReviewTypeBinding := tree.fold fun label children =>
  let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
  let atAnchor := label.cat.note.any (·.syntaxRef == some `actualPersonnel)
  let atTarget := label.cat.note.any (·.syntaxRef == some `actualMembers)
  let atBoard := label.cat.fields.contains ``displaced.board
  let atStaff := label.cat.fields.contains ``displaced.staff
  if kind == 0 && atAnchor then
    node.annotate (fun cat => {cat with note := cat.note.map (fun review =>
      {review with confirmedApposition := some {supplement := `missing, reading := .specifies}})})
  else if kind == 1 && atBoard then
    node.annotate (fun cat => {cat with note := some {description := "Duplicate reference.", syntaxRef := some `actualMembers}})
  else if kind == 2 && atTarget then node.withDependency .obj
  else if kind == 3 && atTarget then
    RoseTree.node (.phrase { linguistic := some .S, dependency := some .advcl } .adjunction) [node]
  else if kind == 4 && atBoard then
    node.annotate (fun cat => {cat with note := some {description := "Competing claim.", confirmedApposition := some {supplement := `actualMembers, reading := .specifies}}})
  else if kind == 5 && atTarget then
    node.annotate (fun cat => {cat with note := cat.note.map (fun review =>
      {review with confirmedApposition := some {supplement := `actualPersonnel, reading := .specifies}})})
  else if kind == 6 && atAnchor then
    node.annotate (fun cat => {cat with note := cat.note.map (fun review =>
      {review with confirmedApposition := some {supplement := `actualPersonnel, reading := .specifies}})})
  else if kind == 7 && atAnchor then
    node.annotate (fun cat => {cat with note := cat.note.map (fun review =>
      {review with confirmedApposition := none})})
  else if kind == 7 && atStaff then
    node.annotate (fun cat => {cat with note := some {description := "Wrong lexical child anchor.", confirmedApposition := some {supplement := `actualMembers, reading := .specifies}}})
  else node

#guard (selected? .enactedinitial).any fun source =>
  (source.tree.nominalMembersAtSyntaxRef? `actualMembers).isSome &&
    ((marked source.tree 1).nominalMembersAtSyntaxRef? `actualMembers).isNone &&
    (marked source.tree 1).components.map (·.text) == source.tree.components.map (·.text)

-- Missing/ambiguous reference, wrong target role, other clause,
-- duplicate claimant, cycle, self reference and lexical-child misbinding.
#guard (selected? .enactedinitial).any fun source =>
  (List.range 8).all fun kind =>
    let wrong := marked source.tree kind
    wrong.components.map (·.text) == source.tree.components.map (·.text) &&
      ((wrong.nominalMembersAtSyntaxRef? `actualPersonnel).bind (fun members => members.mapM (·.frame?))).isNone &&
      ({source with tree := wrong, originCertificate := none}).predicateFrames?.isNone

#guard (selected? .enactedinitial).any fun old =>
  (selected? .amendedlater).any fun current =>
    !checked {old with reading := current.reading, originCertificate := none} &&
    !checked {current with reading := old.reading, originCertificate := none}

#guard
  let original := displacedMarker.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.note.any (·.syntaxRef == some `markerAnchor) then
      node.annotate (fun cat => {cat with note := cat.note.map (fun review =>
        {review with confirmedApposition := some {supplement := `markerTarget, reading := .identifies}})})
    else node
  ((original.nominalMembersAtSyntaxRef? `markerAnchor).bind (fun members => members.mapM (·.frame?))).isSome &&
    (original.predicateExtentFrames? ⟨[]⟩ false).isSome &&
    original.components.map (·.text) == changed.components.map (·.text) &&
    ((changed.nominalMembersAtSyntaxRef? `markerAnchor).bind (fun members => members.mapM (·.frame?))).isNone &&
    (changed.predicateExtentFrames? ⟨[]⟩ false).isNone

end NativeApposition

namespace NativeCorrespondingMembers
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "corresponding-members" titled "Actual corresponding nominal members" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S roles source 1 "1"
    | NOUN .nsubj
      | NOUN
        , { description := "First actual category.", syntaxRef := some `department }
        | DET "each" .det => model departmentScope : CnLaw.LegalModel.ScopeQuantifier := .universal => { explanation := "Each actual category." }
        | NOUN "departments" => model department : ObjectId := ⟨"fixture.pair.department"⟩ => { explanation := "First category." }
      | CCONJ "and"
      | NOUN .conj
        , { description := "Second actual category.", syntaxRef := some `board }
        | DET "each" .det => model boardScope : CnLaw.LegalModel.ScopeQuantifier := .universal => { explanation := "Each actual category." }
        | NOUN "boards" => model board : ObjectId := ⟨"fixture.pair.board"⟩ => { explanation := "Second category." }
    | VERB
      | VERB "adopt" => model adopt : ObjectId := ⟨"fixture.pair.adopt"⟩ => { explanation := "Actual governing predicate." }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN
            , { description := "Director corresponds to departments.", pairedWith := some `department }
            | NOUN "director" => model director : ObjectId := ⟨"fixture.pair.director"⟩ => { explanation := "First office." }
          | CCONJ "and"
          | NOUN .conj
            , { description := "Chair corresponds to boards.", pairedWith := some `board }
            | NOUN "chair" => model chair : ObjectId := ⟨"fixture.pair.chair"⟩ => { explanation := "Second office." }
        | NOUN "accountability" => model accountability : ObjectId := ⟨"fixture.pair.accountability"⟩ => { explanation := "Actual qualified object." }
    | PUNCT "."

-- Subject fields are inferred from actual nominal heads, and the governing
-- predicate remains independently accessible without a named collection.
#guard roles.model.expected.department == roles.department &&
  roles.model.expected.board == roles.board && roles.model.expected.adopt == roles.adopt

private def valid (source : NativeSentenceSource) : Bool :=
  (source.pairedNominalMembers? ``roles.adopt .nsubj .obj .nmod).any fun pairs =>
    pairs.map (fun pair => (pair.left.value,pair.right.value)) ==
      [(some roles.department,some roles.director),(some roles.board,some roles.chair)] &&
    pairs.all (fun pair => pair.left.source != pair.right.source)

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (fixture.nativeSourcesAt edition).any valid

private def mutate (tree : ClauseTree ReviewTypeBinding) (mode : Nat) :
    ClauseTree ReviewTypeBinding := tree.fold fun label children =>
  let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
  let left := label.cat.note.any (fun n => n.syntaxRef == some `department)
  let right := label.cat.note.any (fun n => n.pairedWith == some `department)
  let second := label.cat.note.any (fun n => n.pairedWith == some `board)
  if mode == 0 && right then node.annotate (fun cat =>
    {cat with note := cat.note.map (fun n => {n with pairedWith := none})})
  else if mode == 1 && right then node.annotate (fun cat =>
    {cat with note := cat.note.map (fun n => {n with pairedWith := some `missing})})
  else if mode == 2 && right then node.annotate (fun cat =>
    {cat with note := cat.note.map (fun n => {n with pairedWith := some `board})})
  else if mode == 3 && label.cat.fields.contains ``roles.accountability then
    node.annotate (fun cat => {cat with note := some {description := "Duplicate endpoint.", syntaxRef := some `department}})
  else if mode == 4 && label.cat.fields.contains ``roles.accountability then
    node.annotate (fun cat => {cat with note := some {description := "Wrong role target.", syntaxRef := some `foreign}})
  else if mode == 4 && right then node.annotate (fun cat =>
    {cat with note := cat.note.map (fun n => {n with pairedWith := some `foreign})})
  else if mode == 5 && left then node.withDependency .obl
  else if mode == 6 && (right || second) then node.annotate (fun cat =>
    {cat with note := cat.note.map (fun n => {n with pairedWith := if right then some `board else some `department})})
  else node

#guard [0,1,2,3,4,5].all fun mode => (fixture.nativeSourcesAt .amendedlater).any fun source =>
  let wrong := mutate source.tree mode
  source.tree.components.map (·.text) == wrong.components.map (·.text) &&
    ({source with originCertificate := none, tree := wrong}.pairedNominalMembers? ``roles.adopt .nsubj .obj .nmod).isNone

-- A swapped explicit interpretation is a different actual relation, rather
-- than evidence for the original relation. The kernel does not invent a zip.
#guard (fixture.nativeSourcesAt .amendedlater).any fun source =>
  let changed := {source with originCertificate := none, tree := mutate source.tree 6}
  !valid changed &&
    (changed.pairedNominalMembers? ``roles.adopt .nsubj .obj .nmod).any (fun pairs =>
      pairs.map (fun pair => (pair.left.value,pair.right.value)) ==
        [(some roles.board,some roles.director),(some roles.department,some roles.chair)])


/- Many-to-one is not a positional pairing. Each meeting has a unique
actual associated source subject, and both subjects remain represented. -/
formalized_article manyFixture retained_from .enactedinitial where
  | S arrangement source 2 "1"
    | NOUN .nsubj
      | NOUN
        , { description := "First actor.", syntaxRef := some `firstActor }
        | NOUN "departments" => model department : ObjectId := ⟨"fixture.many.department"⟩ => { explanation := "First actor." }
      | CCONJ "and"
      | NOUN .conj
        , { description := "Second actor.", syntaxRef := some `secondActor }
        | NOUN "boards" => model board : ObjectId := ⟨"fixture.many.board"⟩ => { explanation := "Second actor." }
    | VERB
      | VERB "hold" => model hold : ObjectId := ⟨"fixture.many.hold"⟩ => { explanation := "Actual action." }
      | NOUN .obj
        | NOUN
          , { description := "Department session.", pairedWith := some `firstActor }
          | NOUN "sessions" => model session : ObjectId := ⟨"fixture.many.session"⟩ => { explanation := "First meeting." }
        | CCONJ "or"
        | NOUN .conj
          , { description := "Board meetings.", pairedWith := some `secondActor }
          | NOUN "meetings" => model meeting : ObjectId := ⟨"fixture.many.meeting"⟩ => { explanation := "Second meeting." }
        | PUNCT ","
        | NOUN .conj
          , { description := "Board hearings.", pairedWith := some `secondActor }
          | NOUN "hearings" => model hearing : ObjectId := ⟨"fixture.many.hearing"⟩ => { explanation := "Third meeting." }
    | PUNCT "."

private def manyValid (source : NativeSentenceSource) : Bool :=
  (source.associatedNominalMembers? ``arrangement.hold .nsubj .obj).any fun pairs =>
    pairs.map (fun pair => (pair.left.value,pair.right.value)) ==
      [(some arrangement.department,some arrangement.session),
        (some arrangement.board,some arrangement.meeting),
        (some arrangement.board,some arrangement.hearing)] &&
    (pairs.map (·.right.source)).eraseDups.length == 3 &&
    (pairs.map (·.left.source)).eraseDups.length == 2 &&
    pairs.all (fun pair => pair.left.source != pair.right.source)

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (manyFixture.nativeSourcesAt edition).any manyValid
#guard (manyFixture.nativeSourcesAt .amendedlater).any fun source =>
  (source.pairedNominalMembers? ``arrangement.hold .nsubj .obj .nmod).isNone &&
  (source.associatedNominalMembers? ``arrangement.hold .obj .nsubj).isNone

private def mutateMany (tree : ClauseTree ReviewTypeBinding) (mode : Nat) :
    ClauseTree ReviewTypeBinding := tree.fold fun label children =>
  let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
  let first := label.cat.note.any (fun note => note.pairedWith == some `firstActor)
  if first && mode < 3 then
    let replacement : Option Lean.Name := if mode == 0 then none else if mode == 1 then some `missing else some `secondActor
    node.annotate (fun cat => {cat with note := cat.note.map (fun note => {note with pairedWith := replacement})})
  else if label.cat.fields.contains ``arrangement.hearing && mode == 3 then
    node.annotate (fun cat => {cat with note := some {description := "Duplicate endpoint.", syntaxRef := some `firstActor}})
  else if label.cat.fields.contains ``arrangement.hearing && mode == 4 then
    node.annotate (fun cat => {cat with note := some {description := "Extra source link.", pairedWith := some `firstActor}})
  else node

#guard [0,1,2,3,4].all fun mode =>
  (manyFixture.nativeSourcesAt .amendedlater).any fun source =>
    let wrong := mutateMany source.tree mode
    source.tree.components.map (·.text) == wrong.components.map (·.text) &&
      ({source with originCertificate := none, tree := wrong}.associatedNominalMembers?
        ``arrangement.hold .nsubj .obj).isNone

end NativeCorrespondingMembers

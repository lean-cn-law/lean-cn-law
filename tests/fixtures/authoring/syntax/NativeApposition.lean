import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeAppositionStatic
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects
variable {E : Type} [DecidableEq E] {db : Archive E Label Bindings} {key : ProvisionId}

def auditChange (s : Selected db key) (rows : Program Label Bindings) :
    Option (Archive E Label Bindings) := do
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text &&
    !validate s s.record.site rows)
  let replacement : CnLaw.Syntax.Static.Record Label Bindings := ⟨s.record.site,tree⟩
  return {db with record := fun k e =>
    if k == key && e == s.edition then .ok replacement else db.record k e}

def field (s : Selected db key) (name : Lean.Name) : Option (Cursor s) :=
  (query s name).toOption.map Hit.cursor

def identity {s : Selected db key} (c : Cursor s) : Option ObjectId :=
  c.objectId.toOption

def heads {s : Selected db key} (c : Cursor s) : Option (List ObjectId) := do
  let members ← c.nominalSelections.toOption
  members.mapM (fun m => m.head.objectId.toOption)

end NativeAppositionStatic

namespace NativeApposition
open NativeAppositionStatic CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Interpretation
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

private def editions := [Edition.enactedinitial,.amendedlater]
private def sourceOf (n : Lean.Name) : ArticleId × String :=
  if n == `identity then (1,"Office,namelySecretariatacts")
  else if n == `forms then (2,"entity,includingpublicagencyandprivatebodyacts")
  else if n == `displaced then (3,"Boardthroughofficersacts:chairanddeputysecretary")
  else (4,"institutionacts:includingagency")

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let n ← ([`identity,`forms,`displaced,`displacedMarker] : List Lean.Name).find?
    (fun n => fixture.key n == key)
  let (number,text) := sourceOf n
  return ⟨key,⟨"fixture","native-apposition",number,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref number "1" text⟩

private def database := (registry editionFamily.reference? (fun key ref => do
  let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
  pin key e) pin [fixture]).toOption

private def geometry {db : Archive Edition Label Bindings} {key : ProvisionId}
    (s : Selected db key) (fieldName : Lean.Name) : Option (AppositionGeometry s) := do
  let subject ← field s fieldName
  let head ← subject.nominalHead.toOption
  head.appositionGeometry.toOption

private def formsRow {db : Archive Edition Label Bindings} {key : ProvisionId} {s : Selected db key}
    (member : NominalSelection s) : Option (ObjectId × List ObjectId) := do
  let id ← member.head.objectId.toOption
  let qualifiers ← (member.shared ++ member.dependents).mapM (fun c => c.objectId.toOption)
  return (id,qualifiers)

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `identity) .enactedinitial).toOption
  let subject ← field s `identity.subject
  let [base] ← subject.nominalSelections.toOption | none
  let a ← base.head.appositionGeometry.toOption
  let [other] ← a.members.toOption | none
  return identity base.head == some ⟨"fixture.office"⟩ &&
    base.dependents.isEmpty && base.shared.isEmpty && a.reading == some .identifies &&
    identity a.head == identity base.head && identity other.head == identity base.head &&
    a.head.id != other.head.id && base.head.apposition.isOk).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `forms) .enactedinitial).toOption
  let subject ← field s `forms.subject
  let [base] ← subject.nominalSelections.toOption | none
  let a ← base.head.appositionGeometry.toOption
  let members ← a.members.toOption
  let rows ← members.mapM formsRow
  return identity base.head == some ⟨"fixture.entity"⟩ &&
    base.dependents.isEmpty && base.shared.isEmpty && a.reading == some .specifies &&
    rows == [(⟨"fixture.agency"⟩,[⟨"fixture.public"⟩]),
      (⟨"fixture.body"⟩,[⟨"fixture.private"⟩])]).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `identity) .enactedinitial).toOption
  let rows := s.record.tree.rows.map fun row =>
    if row.names.contains `identity.appositionReading then
      {row with value := row.value.map (List.map fun b => {b with meaning := none})}
    else row
  let altered ← auditChange s rows
  let fresh ← (altered.atEdition (fixture.key `identity) .enactedinitial).toOption
  let a ← geometry fresh `identity.subject
  let [member] ← a.members.toOption | none
  return a.reading.isNone && a.head.apposition.toOption.isNone &&
    identity member.head == some ⟨"fixture.office"⟩).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `forms) .enactedinitial).toOption
  let rows := s.record.tree.rows.map fun row =>
    if row.grammar.dependency == some .appos then
      {row with grammar := {row.grammar with dependency := some .conj}}
    else row
  let altered ← auditChange s rows
  let fresh ← (altered.atEdition (fixture.key `forms) .enactedinitial).toOption
  return (geometry fresh `forms.subject).isNone).getD false

private def checked {db : Archive Edition Label Bindings} {key : ProvisionId} (s : Selected db key) : Bool :=
  (show Option Bool from do
    let act ← field s `displaced.act
    let frame ← (act.predicateContentFor none).toOption
    let [oblique] := frame.obliques | none
    let (_,actual) ← oblique.adposition .obl
    let anchor ← (s.syntaxEndpoint `actualPersonnel).toOption
    let [base] ← actual.nominalSelections.toOption | none
    let a ← base.head.appositionGeometry.toOption
    let target ← (s.syntaxEndpoint `actualMembers).toOption
    let members ← a.members.toOption
    let rows ← members.mapM formsRow
    return actual.id == anchor.id && identity base.head == some ⟨"fixture.staff"⟩ &&
      frame.object.isNone && base.dependents.isEmpty && base.shared.isEmpty &&
      rows == [(⟨"fixture.chair"⟩,[]),(⟨"fixture.secretary"⟩,[⟨"fixture.deputy"⟩])] &&
      a.host.id == anchor.id && a.supplement.id == target.id &&
      a.reading == some .specifies && members.length == 2 &&
      members.all (fun m => m.head.id != a.head.id && a.supplement.id != a.host.id)).getD false

#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `displaced) e).toOption
  return checked s).getD false

#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `displaced) e).toOption
  return checked s && (s.syntaxEndpoint `actualPersonnel).isOk &&
    (s.syntaxEndpoint `missing).toOption.isNone).getD false

private def marked (rows : Program Label Bindings) (kind : Nat) : Program Label Bindings :=
  rows.flatMap fun row =>
    let g := row.grammar
    let n := g.details
    let atAnchor := n.syntaxRef == some `actualPersonnel
    let atTarget := n.syntaxRef == some `actualMembers
    let atBoard := row.names.contains `displaced.board
    let atStaff := row.names.contains `displaced.staff
    let claim := fun target => some ({supplement := target,reading := .specifies} : ConfirmedApposition)
    let update := fun details => {row with grammar := {g with details := details}}
    if kind == 0 && atAnchor then [update {n with confirmedApposition := claim `missing}]
    else if kind == 1 && atBoard then [update {n with syntaxRef := some `actualMembers}]
    else if kind == 2 && atTarget then [{row with grammar := {g with dependency := some .obj}}]
    else if kind == 3 && atTarget then
      let outer : Row Label Bindings :=
        {shape := .branch 1, grammar := {category := .S, dependency := some .advcl, adjunction := true}}
      [row,outer]
    else if kind == 4 && atBoard then [update {n with confirmedApposition := claim `actualMembers}]
    else if kind == 5 && atTarget then [update {n with confirmedApposition := claim `actualPersonnel}]
    else if kind == 6 && atAnchor then [update {n with confirmedApposition := claim `actualPersonnel}]
    else if kind == 7 && atAnchor then [update {n with confirmedApposition := none}]
    else if kind == 7 && atStaff then [update {n with confirmedApposition := claim `actualMembers}]
    else [row]

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `displaced) .enactedinitial).toOption
  let altered ← auditChange s (marked s.record.tree.rows 1)
  let fresh ← (altered.atEdition (fixture.key `displaced) .enactedinitial).toOption
  return (s.syntaxEndpoint `actualMembers).isOk &&
    (fresh.syntaxEndpoint `actualMembers).toOption.isNone).getD false

#guard (List.range 8).all fun kind => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `displaced) .enactedinitial).toOption
  guard (checked s)
  let altered ← auditChange s (marked s.record.tree.rows kind)
  let fresh ← (altered.atEdition (fixture.key `displaced) .enactedinitial).toOption
  let anchor ← (fresh.syntaxEndpoint `actualPersonnel).toOption
  let head ← anchor.nominalHead.toOption
  return !checked fresh && head.appositionGeometry.toOption.isNone &&
    head.apposition.toOption.isNone).getD false

#guard (show Option Bool from do
  let db ← database
  let old ← (db.atEdition (fixture.key `displaced) .enactedinitial).toOption
  let current ← (db.atEdition (fixture.key `displaced) .amendedlater).toOption
  return checked old && checked current &&
    !validate old current.record.site old.record.tree.rows &&
    !validate current old.record.site current.record.tree.rows).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `displacedMarker) .enactedinitial).toOption
  let anchor ← (s.syntaxEndpoint `markerAnchor).toOption
  let head ← anchor.nominalHead.toOption
  let rows := s.record.tree.rows.map fun row =>
    let n := row.grammar.details
    if n.syntaxRef == some `markerAnchor then {row with grammar := {row.grammar with
      details := {n with confirmedApposition := some {supplement := `markerTarget,reading := .identifies}}}}
    else row
  let altered ← auditChange s rows
  let fresh ← (altered.atEdition (fixture.key `displacedMarker) .enactedinitial).toOption
  let wrong ← (fresh.syntaxEndpoint `markerAnchor).toOption
  let wrongHead ← wrong.nominalHead.toOption
  return head.apposition.isOk && wrongHead.appositionGeometry.toOption.isNone &&
    wrongHead.apposition.toOption.isNone).getD false

end NativeApposition

namespace NativeCorrespondingMembers
open NativeAppositionStatic CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel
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

private def editions := [Edition.enactedinitial,.amendedlater]

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (number,text) ← if key == fixture.key `roles then
      some (1,"eachdepartmentsandeachboardsadoptdirectorandchairaccountability.")
    else if key == manyFixture.key `arrangement then
      some (2,"departmentsandboardsholdsessionsormeetings,hearings.") else none
  return ⟨key,⟨"fixture","corresponding-members",number,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref number "1" text⟩

private def database := (registry editionFamily.reference? (fun key ref => do
  let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
  pin key e) pin [fixture,manyFixture]).toOption

private def pairsAt {db : Archive Edition Label Bindings} {key : ProvisionId}
    (s : Selected db key) (many : Bool) : Option (List (Cursor s × Cursor s)) := do
  let verb ← field s (if many then `arrangement.hold else `roles.adopt)
  let p ← (verb.predicateContentFor none).toOption
  let subjects ← p.subject
  let object ← p.object
  if many then (subjects.associatedMembers object).toOption
  else
    let some qualifier ← (object.nominalModifier .nmod).toOption | none
    (subjects.pairedMembers qualifier).toOption

private def pairIds {db : Archive Edition Label Bindings} {key : ProvisionId} {s : Selected db key}
    (pairs : List (Cursor s × Cursor s)) : Option (List (ObjectId × ObjectId)) :=
  pairs.mapM fun (l,r) => do
    let l ← l.nominalHead.toOption
    let r ← r.nominalHead.toOption
    return (← l.objectId.toOption, ← r.objectId.toOption)

private def valid {db : Archive Edition Label Bindings} {key : ProvisionId} (s : Selected db key) : Bool :=
  (pairsAt s false).any fun pairs =>
    pairIds pairs == some [(⟨"fixture.pair.department"⟩,⟨"fixture.pair.director"⟩),
      (⟨"fixture.pair.board"⟩,⟨"fixture.pair.chair"⟩)] &&
      pairs.all (fun (l,r) => l.id != r.id)

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `roles) .enactedinitial).toOption
  let department ← field s `roles.department
  let board ← field s `roles.board
  let adopt ← field s `roles.adopt
  let frame ← (adopt.predicateContentFor none).toOption
  let subject ← frame.subject
  return identity department == some ⟨"fixture.pair.department"⟩ &&
    identity board == some ⟨"fixture.pair.board"⟩ &&
    identity adopt == some ⟨"fixture.pair.adopt"⟩ &&
    heads subject == some [⟨"fixture.pair.department"⟩,⟨"fixture.pair.board"⟩]).getD false

#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `roles) e).toOption
  return valid s).getD false

private def mutate (rows : Program Label Bindings) (mode : Nat) : Program Label Bindings :=
  rows.map fun row =>
    let g := row.grammar
    let n := g.details
    let left := n.syntaxRef == some `department
    let right := n.pairedWith == some `department
    let second := n.pairedWith == some `board
    let atObject := row.names.contains `roles.accountability
    let update := fun details => {row with grammar := {g with details := details}}
    if mode == 0 && right then update {n with pairedWith := none}
    else if mode == 1 && right then update {n with pairedWith := some `missing}
    else if mode == 2 && right then update {n with pairedWith := some `board}
    else if mode == 3 && atObject then update {n with syntaxRef := some `department}
    else if mode == 4 && atObject then update {n with syntaxRef := some `foreign}
    else if mode == 4 && right then update {n with pairedWith := some `foreign}
    else if mode == 5 && left then {row with grammar := {g with dependency := some .obl}}
    else if mode == 6 && (right || second) then update {n with
      pairedWith := if right then some `board else some `department}
    else row

#guard [0,1,2,3,4,5].all fun mode => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `roles) .amendedlater).toOption
  guard (valid s)
  let altered ← auditChange s (mutate s.record.tree.rows mode)
  let fresh ← (altered.atEdition (fixture.key `roles) .amendedlater).toOption
  return (pairsAt fresh false).isNone).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `roles) .amendedlater).toOption
  let altered ← auditChange s (mutate s.record.tree.rows 6)
  let fresh ← (altered.atEdition (fixture.key `roles) .amendedlater).toOption
  let pairs ← pairsAt fresh false
  return valid s && !valid fresh && pairIds pairs ==
    some [(⟨"fixture.pair.board"⟩,⟨"fixture.pair.director"⟩),
      (⟨"fixture.pair.department"⟩,⟨"fixture.pair.chair"⟩)]).getD false

private def manyValid {db : Archive Edition Label Bindings} {key : ProvisionId} (s : Selected db key) : Bool :=
  (pairsAt s true).any fun pairs =>
    pairIds pairs == some [(⟨"fixture.many.department"⟩,⟨"fixture.many.session"⟩),
      (⟨"fixture.many.board"⟩,⟨"fixture.many.meeting"⟩),
      (⟨"fixture.many.board"⟩,⟨"fixture.many.hearing"⟩)] &&
    (pairs.map (·.2.id)).eraseDups.length == 3 &&
    (pairs.map (·.1.id)).eraseDups.length == 2 &&
    pairs.all (fun (l,r) => l.id != r.id)

#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (manyFixture.key `arrangement) e).toOption
  return manyValid s).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (manyFixture.key `arrangement) .amendedlater).toOption
  let verb ← field s `arrangement.hold
  let p ← (verb.predicateContentFor none).toOption
  let subject ← p.subject
  let object ← p.object
  return manyValid s && (subject.pairedMembers object).toOption.isNone &&
    (object.associatedMembers subject).toOption.isNone &&
    ((object.nominalModifier .nmod).toOption.any Option.isNone)).getD false

private def mutateMany (rows : Program Label Bindings) (mode : Nat) : Program Label Bindings :=
  rows.map fun row =>
    let g := row.grammar
    let n := g.details
    let update := fun details => {row with grammar := {g with details := details}}
    if n.pairedWith == some `firstActor && mode < 3 then
      let replacement : Option Lean.Name :=
        if mode == 0 then none else if mode == 1 then some `missing else some `secondActor
      update {n with pairedWith := replacement}
    else if row.names.contains `arrangement.hearing && mode == 3 then
      update {n with syntaxRef := some `firstActor}
    else if row.names.contains `arrangement.hearing && mode == 4 then
      update {n with pairedWith := some `firstActor}
    else row

#guard [0,1,2,3,4].all fun mode => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (manyFixture.key `arrangement) .amendedlater).toOption
  guard (manyValid s)
  let altered ← auditChange s (mutateMany s.record.tree.rows mode)
  let fresh ← (altered.atEdition (manyFixture.key `arrangement) .amendedlater).toOption
  return (pairsAt fresh true).isNone).getD false

end NativeCorrespondingMembers

import CnLaw.Kernel.Syntax.Tree.TemporalProhibition
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
namespace TemporalNominalReference
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "temporal-nominal-reference" titled "Actual temporal event and distinct referent" where
  enacted ("initial",20260101)
formalized_article fixture retained_from .enactedinitial where
  | S conduct source 1 "1"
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

formalized_article multipleFixture retained_from .enactedinitial where
  | S multiple source 1 "1"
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

private def operatorId : ObjectId := ⟨"fixture.operator"⟩
private def licensed : ObjectId := ⟨"fixture.licensed"⟩
private def useAction : ObjectId := ⟨"fixture.use"⟩
private def permit : ObjectId := ⟨"fixture.permit"⟩
private def license : ObjectId := ⟨"fixture.license"⟩
private def harm : ObjectId := ⟨"fixture.harm"⟩
private def interests : ObjectId := ⟨"fixture.interests"⟩
private def state : ObjectId := ⟨"fixture.state"⟩
private def community : ObjectId := ⟨"fixture.community"⟩
private def lawful : ObjectId := ⟨"fixture.lawful"⟩
private def rights : ObjectId := ⟨"fixture.rights"⟩
private def freedoms : ObjectId := ⟨"fixture.freedoms"⟩
private def agent : ObjectId := ⟨"fixture.agent"⟩
private def victim : ObjectId := ⟨"fixture.victim"⟩
private def other : ObjectId := ⟨"fixture.other"⟩
private def eventId : ObjectId := ⟨"fixture.event"⟩
private def unrelatedEvent : ObjectId := ⟨"fixture.unrelated-event"⟩
private def statuses : List FactStatus := [.established,.negated,.undetermined]

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let extra ← if key == fixture.key `conduct then some ""
    else if key == multipleFixture.key `multiple then some "whiletimeusingpermit" else none
  let text := "licensedoperatorduringtimeusingpermitorlicense" ++ extra ++
    "must notharmstateandcommunityinterestsandotheroperatorslawfulrightsandfreedoms"
  return ⟨key,⟨"fixture","temporal-nominal-reference",1,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref 1 "1" text⟩

private def database (many : Bool := false) := (registry editionFamily.reference? (fun key ref => do
  let actual ← editionFamily.reference? .enactedinitial
  guard (actual == ref)
  pin key .enactedinitial) pin [if many then multipleFixture else fixture]).toOption

private def field {db : Registry Edition} {k : ProvisionId}
    (s : Selected db k) (name : Lean.Name) : Option (Cursor s) :=
  (query s name).toOption.map Hit.cursor

private def geometry {db : Registry Edition} {k : ProvisionId}
    (s : Selected db k) (many : Bool) : Option (TemporalProhibition s) := do
  let hit ← field s (if many then `multiple.harm else `conduct.harm)
  hit.temporalProhibition.toOption

private def single : Option Bool := do
  let db ← database false
  let s ← (db.atEdition (fixture.key `conduct) .enactedinitial).toOption
  let rule ← geometry s false
  return rule.frame.predicate.objectId.toOption == some harm &&
    rule.frame.modal.any (·.modality == some .prohibition)

#guard single == some true

#guard (show Option Bool from do
  let db ← database false
  let s ← (db.atEdition (fixture.key `conduct) .enactedinitial).toOption
  let rule ← geometry s false
  let [context] := rule.contexts | none
  let timing ← field s `conduct.timing
  let action ← field s `conduct.useAction
  return rule.frame.modal.any (·.modality == some .prohibition) &&
    context.scope.period.id == timing.id && context.scope.content.predicate.id == action.id &&
    context.scope.content.predicate.objectId.toOption == some useAction &&
    context.members.map (·.identity) == [permit,license]).getD false

#guard (show Option Bool from do
  let db ← database false
  let s ← (db.atEdition (fixture.key `conduct) .enactedinitial).toOption
  let rule ← geometry s false
  let letPublic := rule.targets.filter (·.object.identity == .object interests)
  let personal := rule.targets.filter (·.object.identity != .object interests)
  let otherNode ← field s `conduct.otherOperator
  let marker ← field s `conduct.distinct
  return (rule.targets.map (·.object.identity)).eraseDups ==
      [.object interests,.object rights,.object freedoms] &&
    letPublic.map (·.owner.member.identity) == [.object state,.object community] &&
    letPublic.all (fun row => row.qualifications.isEmpty && row.owner.referring.isNone) &&
    personal.map (·.object.identity) == [.object rights,.object freedoms] &&
    personal.all (fun row => row.owner.relation == .nmod &&
      row.owner.member.identity == .object operatorId && row.owner.member.occurrence == otherNode.id &&
      row.owner.referring == some (marker.id,.distinctFromDependency .nsubj) &&
      row.qualifications.map (fun q => (q.relation,q.member.identity)) == [(.amod,.object lawful)] &&
      row.owner.governor == row.object.occurrence && row.qualifications.all (·.governor == row.object.occurrence)) &&
    rule.jurisdiction.isNone && rule.actorClass.identity == operatorId &&
    rule.actorQualifications.map (fun q => (q.relation,q.member.identity)) == [(.amod,licensed)]).getD false

private def factsFor (key : FactKey ObjectId) (target owner _person : ObjectId)
    (identity legal injury : FactStatus) (first second : FactStatus)
    (firstContext secondContext : Option Nat) : FactStatus :=
  match key.role with
  | .qualifiedMembership who category qualifiers =>
    if who == agent && category.identity == operatorId &&
        qualifiers.map (·.member.identity) == [.object licensed] then identity
    else if (who == victim || who == agent) && category.identity == operatorId &&
        qualifiers.isEmpty then .established else .undetermined
  | .relation who action _ =>
    if who != agent || action != useAction then .undetermined
    else if firstContext == some key.occurrence then first
    else if secondContext == some key.occurrence then second else .undetermined
  | .association who criterion _actual =>
    if who == victim && criterion == lawful then legal else .undetermined
  | .contextualAction who action contexts actual actualOwner =>
    if who == agent && action == harm && actual == target && actualOwner == owner &&
      !contexts.isEmpty && contexts.all (fun c => c.predicate.identity == some useAction) then injury
    else .undetermined
  | _ => .undetermined

private def observe {db : Registry Edition} {k : ProvisionId} {s : Selected db k}
    (rule : TemporalProhibition s) (kind target owner person : ObjectId)
    (scope first identity legal injury : FactStatus)
    (inSameEvent : Bool := true) (many : Bool := false)
    (second : Option FactStatus := none) : Option (FactStatus × List ProtectedReport) := do
  let firstScope ← rule.contexts.head?
  let selections : List TemporalEventSelection :=
    if many && second.isSome then
      match rule.contexts[1]? with
      | some context => [⟨firstScope.scope.period.id,kind⟩,⟨context.scope.period.id,kind⟩]
      | none => []
    else [⟨firstScope.scope.period.id,kind⟩]
  let demands ← (rule.demands eventId agent selections person).toOption
  let firstKey := demands.contexts.head?.bind (fun c => c.observation.map (·.occurrence))
  let secondKey := demands.contexts[1]?.bind (fun c => c.observation.map (·.occurrence))
  let keys := [demands.holder] ++ demands.contexts.filterMap (·.observation) ++
    demands.reports.flatMap (fun r => r.membership.toList ++ r.qualifiers ++ r.damage.toList)
  let facts := keys.eraseDups.map fun key =>
    let status := factsFor key target owner person identity legal injury first
      (second.getD .undetermined) firstKey secondKey
    let wrongEvent := !inSameEvent && (match key.role with
      | .relation .. | .contextualAction .. => true
      | _ => false)
    (if wrongEvent then {key with instanceId := unrelatedEvent} else key,status)
  return demands.evaluate scope facts

private def singleCase (kind target owner person : ObjectId)
    (scope first identity legal injury : FactStatus) (sameEvent : Bool := true) :
    Option (FactStatus × List ProtectedReport) := do
  let db ← database false
  let s ← (db.atEdition (fixture.key `conduct) .enactedinitial).toOption
  let rule ← geometry s false
  observe rule kind target owner person scope first identity legal injury sameEvent

-- The former unconditioned entry cannot bypass the source. No actual
-- temporal choice is an unknown premise even if the holder is established.
#guard (show Option Bool from do
  let db ← database false
  let s ← (db.atEdition (fixture.key `conduct) .enactedinitial).toOption
  let rule ← geometry s false
  let demands ← (rule.demands eventId agent [] victim).toOption
  let (due,rows) := demands.evaluate .established [(demands.holder,.established)]
  return due == .undetermined && rows.length == 4 &&
    rows.all (·.status == .undetermined)).getD false

#guard [permit,license].all fun kind =>
  statuses.all fun event => statuses.all fun legal => statuses.all fun injury =>
    (singleCase kind rights victim victim .established event .established legal injury).any
      (fun (due,reports) => due == event &&
        reports.map (fun r => (r.target,r.owner,r.status)) ==
          [(.object interests,.object state,event.and .undetermined),
           (.object interests,.object community,event.and .undetermined),
           (.object rights,.object operatorId,(event.and legal).and injury),
           (.object freedoms,.object operatorId,(event.and legal).and .undetermined)])

#guard statuses.all fun event => statuses.all fun legal => statuses.all fun injury =>
  (singleCase permit interests state victim .established event .established legal injury).any
    (fun (due,reports) => due == event &&
      (reports.take 2).map (·.status) == [event.and injury,event.and .undetermined])

#guard (singleCase permit rights agent agent .established .established .established .established .established).any
  (fun (_,reports) => reports.length == 4 && (reports.drop 2).all (·.status == .negated))

#guard (singleCase other rights victim victim .established .established .established .established .established).any
  (fun (due,reports) => due == .negated && reports.length == 4 && reports.all (·.status == .negated))

#guard (singleCase permit rights victim victim .established .established .established .established .established false).any
  (fun (due,reports) => due == .undetermined && reports.length == 4 && reports.all (·.observed == .undetermined))

-- Re-certify the actual changed rows only after rejecting stale source
-- authority; changed meaning must not preserve the old factual demands.
#guard [`conduct.timing,`conduct.distinct].all fun name => (show Option Bool from do
  let db ← database false
  let s ← (db.atEdition (fixture.key `conduct) .enactedinitial).toOption
  let original ← geometry s false
  let rows := s.record.tree.rows.map fun row =>
    if row.names.contains name then {row with value := row.value.map (List.map fun payload =>
      {payload with meaning := none})} else row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
  let replacement : CnLaw.Syntax.Static.Record Label Bindings := ⟨s.record.site,tree⟩
  let altered := {db with record := fun key e =>
      if key == fixture.key `conduct && e == s.edition then .ok replacement else db.record key e}
  let fresh ← (altered.atEdition (fixture.key `conduct) .enactedinitial).toOption
  if name == `conduct.timing then return (geometry fresh false).isNone
  else
    match geometry fresh false with
    | none => return true
    | some changed =>
      let context ← original.contexts.head?
      let selection : List TemporalEventSelection := [⟨context.scope.period.id,permit⟩]
      let old ← (original.demands eventId agent selection victim).toOption
      let new ← (changed.demands eventId agent selection victim).toOption
      return (old.reports.drop 2).map (·.damage) != (new.reports.drop 2).map (·.damage) &&
        (new.reports.drop 2).all (fun r => r.ownerIdentity == operatorId && r.membership.isNone)).getD false

#guard (show Option Bool from do
  let db ← database true
  let s ← (db.atEdition (multipleFixture.key `multiple) .enactedinitial).toOption
  let rule ← geometry s true
  let first ← field s `multiple.timing
  let second ← field s `multiple.secondTiming
  return rule.contexts.map (·.scope.period.id) == [first.id,second.id] &&
    first.id != second.id &&
    rule.contexts.map (fun c => c.members.map (·.identity)) == [[permit,license],[permit]] &&
    (rule.contexts.map (·.scope.content.predicate.id)).eraseDups.length == 2).getD false

#guard statuses.all fun first => statuses.all fun second => (show Option Bool from do
  let db ← database true
  let s ← (db.atEdition (multipleFixture.key `multiple) .enactedinitial).toOption
  let rule ← geometry s true
  let result ← observe rule permit rights victim victim .established first .established
    .established .established true true (some second)
  return result.1 == first.and second).getD false

#guard (show Option Bool from do
  let db ← database true
  let s ← (db.atEdition (multipleFixture.key `multiple) .enactedinitial).toOption
  let rule ← geometry s true
  let result ← observe rule permit rights victim victim .established .established .established
    .established .established true true none
  return result.1 == .undetermined).getD false

end TemporalNominalReference

namespace NativePositiveReferentGroups
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel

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
    | NOUN .nsubj as outerGroup
      , { description := "Actual outer antecedent group." }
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
  | S categoryOrigin source 7 "1"
    | NOUN "commissions" .nsubj export_term commissionTerm =>
        model category : ObjectRef := (.category ⟨"fixture.classification.state-organ"⟩ ⟨"fixture.commission"⟩)
    | VERB "act" => model act : ObjectId := ⟨"fixture.act.commission"⟩
    | PUNCT "."
  | S citedRelative source 8 "1"
    | NOUN .nsubj
      , { description := "Actual governing subject.", syntaxRef := some `citedCommission }
      | NOUN "commissions" => use_term categoryOrigin.commissionTerm as commissions
    | VERB
      | VERB "recognize" => model recognize : ObjectId := ⟨"fixture.recognize"⟩
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB "produce" => model produce : ObjectId := ⟨"fixture.produce"⟩
          | PRON "them" .obj =>
              model reference : ReferentConstraint := (.sameFromSource `citedCommission)
          | PART "that" .mark
        | NOUN "bodies" => model bodies : ObjectId := ⟨"fixture.bodies"⟩
    | PUNCT "."
  | S endpointNames source 9 "1"
    | NOUN .nsubj as structural as alsoStructural model semanticOnly : ObjectId := ⟨"fixture.named.officer"⟩
      , { syntaxRef := some `legacyAnchor }
      | NOUN "officer"
    | VERB "acts" => model act : ObjectId := ⟨"fixture.named.act"⟩
    | PUNCT "."

private def editions := [Edition.enactedinitial,.amendedlater]

private def occurrenceNames : List (Lean.Name × ArticleId × String) :=
  [(`roleGroup,1,"membersandmembersconsultthem."),
   (`explicitOne,2,"officerconsultsherself."),
   (`nested,3,"boardsanddepartmentsdeclaretheyact."),
   (`foreign,4,"personconsultsher."),
   (`future,5,"theyconsultboards."),
   (`sibling,6,"boardacts;officerconsultsit."),
   (`categoryOrigin,7,"commissionsact."),
   (`citedRelative,8,"commissionsrecognizeproducethemthatbodies."),
   (`endpointNames,9,"officeracts.")]

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (_,number,text) ← occurrenceNames.find? (fun (name,_,_) => referentFixture.key name == key)
  return ⟨key,⟨"fixture","positive-referent-groups",number,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref number "1" text⟩

private def database := (registry editionFamily.reference? (fun key ref => do
  let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
  pin key e) pin [referentFixture]).toOption

private def locate {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) (name : Lean.Name) : Option (Cursor s) :=
  (query s name).toOption.map Hit.cursor

private def auditedChange {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) (rows : Program Label Bindings) : Option (Registry Edition) := do
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text &&
    !validate s s.record.site rows)
  let replacement : CnLaw.Syntax.Static.Record Label Bindings := ⟨s.record.site,tree⟩
  return {db with record := fun k e =>
    if k == key && e == s.edition then .ok replacement else db.record k e}

#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (referentFixture.key `roleGroup) e).toOption
  let reference ← locate s `roleGroup.reference
  let first ← locate s `roleGroup.first
  let second ← locate s `roleGroup.second
  let actual ← reference.positiveReferent.toOption
  return actual.members.map Prod.snd == [.object ⟨"fixture.same.identity"⟩,
    .object ⟨"fixture.same.identity"⟩] &&
    first.objectReference.toOption == second.objectReference.toOption &&
    first.id != second.id && (actual.members.map (·.1.id)).eraseDups.length == 2 &&
    actual.members.map (·.1.id) == [first.id,second.id] && actual.nominal.length == 2 &&
    (actual.observe (fun member _ => if member.id == first.id then
      CnLaw.Organization.FactStatus.established else CnLaw.Organization.FactStatus.undetermined)).map
      Prod.snd == [CnLaw.Organization.FactStatus.established,CnLaw.Organization.FactStatus.undetermined]).getD false

#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (referentFixture.key `explicitOne) e).toOption
  let reference ← locate s `explicitOne.reference
  let actual ← reference.positiveReferent.toOption
  let anchor ← (s.syntaxEndpoint `actualOne).toOption
  let original ← pin (referentFixture.key `explicitOne) e
  return s.record.site == original && actual.members.map Prod.snd == [.object ⟨"fixture.officer"⟩] &&
    actual.reference.id == reference.id && actual.antecedent.id == anchor.id &&
    actual.reference.id != actual.antecedent.id).getD false

#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (referentFixture.key `nested) e).toOption
  let reference ← locate s `nested.reference
  let actual ← reference.positiveReferent.toOption
  let localAnchor ← (s.syntaxEndpoint `outerGroup).toOption
  let exactAnchor ← (s.syntaxEndpoint `nested.outerGroup).toOption
  return actual.members.map Prod.snd == [.object ⟨"fixture.board"⟩,.object ⟨"fixture.department"⟩] &&
    (actual.members.map (·.1.id)).eraseDups.length == 2 &&
    actual.antecedent.id == localAnchor.id && localAnchor.id == exactAnchor.id &&
    (s.syntaxEndpoint `explicitOne.actualOne).toOption.isNone).getD false

-- Two explicit structural aliases and one old label identify the same
-- occurrence. A co-located semantic model has no syntax-endpoint authority.
#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (referentFixture.key `endpointNames) e).toOption
  let model ← locate s `endpointNames.semanticOnly
  let aliases ← [`structural,`alsoStructural,`legacyAnchor,
    `endpointNames.structural,`endpointNames.alsoStructural].mapM
      (fun name => (s.syntaxEndpoint name).toOption)
  return aliases.all (fun c => c.id == model.id) &&
    model.objectId.toOption == some ⟨"fixture.named.officer"⟩ &&
    model.node.row.grammar.details.syntaxRefs == [`structural,`alsoStructural,`legacyAnchor] &&
    (s.syntaxEndpoint `semanticOnly).toOption.isNone &&
    (s.syntaxEndpoint `endpointNames.semanticOnly).toOption.isNone).getD false

-- Duplicate spellings at one occurrence do not create another endpoint.
-- The same genuine structural or legacy alias on another source does.
#guard [`structural,`legacyAnchor].all fun anchorName => [false,true].all fun conflicting => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (referentFixture.key `endpointNames) .amendedlater).toOption
  let target := if conflicting then `endpointNames.act else `endpointNames.semanticOnly
  let altered ← auditedChange s (s.record.tree.rows.map fun row =>
    if row.names.contains target then
      {row with grammar.details.syntaxRefs := row.grammar.details.syntaxRefs ++ [anchorName]}
    else row)
  let fresh ← (altered.atEdition (referentFixture.key `endpointNames) .amendedlater).toOption
  if conflicting then
    let .error .conflict := fresh.syntaxEndpoint anchorName | none
    return true
  else
    let chosen ← (fresh.syntaxEndpoint anchorName).toOption
    let original ← locate fresh `endpointNames.semanticOnly
    return chosen.id == original.id).getD false

#guard [`foreign,`future,`sibling].all fun name => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (referentFixture.key name) .amendedlater).toOption
  let reference ← locate s (Lean.Name.str name "reference")
  return reference.positiveReferent.toOption.isNone).getD false

private def mutateOne (rows : Program Label Bindings) (mode : Nat) : Program Label Bindings :=
  rows.map fun row =>
    let g := row.grammar
    let n := g.details
    let target := n.syntaxRefs == [`actualOne]
    let predicate := row.names.contains `explicitOne.consult
    let reference := row.names.contains `explicitOne.reference
    let update := fun details => {row with grammar := {g with details := details}}
    if target && (mode == 0 || mode == 2 || mode == 3) then update {n with syntaxRefs := []}
    else if predicate && (mode == 1 || mode == 2) then update {n with syntaxRefs := [`actualOne]}
    else if reference && mode == 3 then update {n with syntaxRefs := [`actualOne]}
    else if reference && mode == 4 then
      {row with value := row.value.map (List.map fun payload =>
        {payload with meaning := some (.referentConstraint (.sameFromDependency .iobj))})}
    else row

#guard [0,1,2,3,4].all fun mode => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (referentFixture.key `explicitOne) .amendedlater).toOption
  let original ← locate s `explicitOne.reference
  guard (original.positiveReferent.isOk)
  let altered ← auditedChange s (mutateOne s.record.tree.rows mode)
  let fresh ← (altered.atEdition (referentFixture.key `explicitOne) .amendedlater).toOption
  let reference ← locate fresh `explicitOne.reference
  return reference.positiveReferent.toOption.isNone).getD false

#guard (show Option Bool from do
  let db ← database
  let initial ← (db.atEdition (referentFixture.key `explicitOne) .enactedinitial).toOption
  let later ← (db.atEdition (referentFixture.key `explicitOne) .amendedlater).toOption
  let reference ← locate initial `explicitOne.reference
  let other ← locate later `explicitOne.reference
  return reference.positiveReferent.isOk && other.positiveReferent.isOk &&
    initial.record.site.source.quotation == later.record.site.source.quotation &&
    initial.record.site.source.provision != later.record.site.source.provision &&
    !validate initial later.record.site initial.record.tree.rows).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (referentFixture.key `nested) .amendedlater).toOption
  let original ← locate s `nested.reference
  guard (original.positiveReferent.isOk)
  let rows := s.record.tree.rows.map fun row =>
    if row.grammar.dependency == some .ccomp then
      {row with grammar := {row.grammar with dependency := some .conj}}
    else row
  let altered ← auditedChange s rows
  let fresh ← (altered.atEdition (referentFixture.key `nested) .amendedlater).toOption
  let reference ← locate fresh `nested.reference
  return reference.positiveReferent.toOption.isNone).getD false

-- Pure exported category, no local identity declaration; the actual
-- relative pronoun points to an earlier source occurrence, not a member.
#guard editions.all fun e => (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (referentFixture.key `citedRelative) e).toOption
  let reference ← locate s `citedRelative.reference
  let antecedent ← (s.syntaxEndpoint `citedCommission).toOption
  let cited ← locate s `citedRelative.commissions
  let actual ← reference.positiveReferent.toOption
  return cited.objectId.toOption.isNone &&
    cited.node.row.value.isNone &&
    actual.antecedent.id == antecedent.id &&
    actual.members.map (·.1.id) == [cited.id] &&
    actual.members.map Prod.snd ==
      [.category ⟨"fixture.classification.state-organ"⟩ ⟨"fixture.commission"⟩]).getD false

-- A canonical cited identity carrying a referring constraint is NOT
-- an independent antecedent, even if the ordinary identity query works.
#guard (show Option Bool from do
  let db ← database
  let origin ← (db.atEdition (referentFixture.key `categoryOrigin) .amendedlater).toOption
  let original ← (db.atEdition (referentFixture.key `citedRelative) .amendedlater).toOption
  let actual ← locate original `citedRelative.reference
  guard actual.positiveReferent.isOk
  let rows := origin.record.tree.rows.map fun row =>
    if row.names.contains `categoryOrigin.category then
      {row with value := row.value.map (List.map fun payload =>
        {payload with meaning := some (.referentConstraint (.sameFromSource `citedCommission))})}
    else row
  let altered ← auditedChange origin rows
  let fresh ← (altered.atEdition (referentFixture.key `citedRelative) .amendedlater).toOption
  let ref ← locate fresh `citedRelative.reference
  let cited ← locate fresh `citedRelative.commissions
  return cited.objectReference.toOption ==
      some (.category ⟨"fixture.classification.state-organ"⟩ ⟨"fixture.commission"⟩) &&
    ref.positiveReferent.toOption.isNone).getD false

end NativePositiveReferentGroups

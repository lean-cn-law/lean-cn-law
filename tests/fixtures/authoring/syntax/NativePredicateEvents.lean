import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Query.SourceQueries.BranchEvents
import CnLaw.Kernel.Syntax.Tree.Relation

namespace NativePredicateEvents
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "predicate-events" titled "Actual source event roles" where
  enacted ("initial",20260101)
formalized_article fixture retained_from .enactedinitial where
  | S distinct source 1 "1"
    | NOUN .nsubj
      | NOUN "body" .nmod => model owner : ObjectId := ⟨"fixture.body"⟩ => { explanation := "Actual owner." }
      | NOUN "chair" => model chair : ObjectId := ⟨"fixture.chair"⟩ => { explanation := "Actual office." }
    | VERB as event
      | VERB "reports" => model report : ObjectId := ⟨"fixture.report"⟩ => { explanation := "Actual action." }
      | ADP .adjunction .obl
        | ADP "to", { explanation := "Grammatical preposition." }
        | NOUN .obl
          | NOUN "committee" => model committee : ObjectRef := (.category ⟨"fixture.bodies"⟩ ⟨"fixture.committee"⟩) => { explanation := "First category." }
          | CCONJ "and"
          | NOUN "congress" .conj => model congress : ObjectRef := (.category ⟨"fixture.bodies"⟩ ⟨"fixture.congress"⟩) => { explanation := "Second category." }
  | S duplicate source 1 "2"
    | NOUN .nsubj
      | NOUN "body" .nmod => model owner := distinct.owner => { explanation := "Same actual owner." }
      | NOUN "chair" => model chair := distinct.chair => { explanation := "Same actual office." }
    | VERB as event
      | VERB "reports" => model report := distinct.report => { explanation := "Same action in a different occurrence." }
      | ADP .adjunction .obl
        | ADP "to", { explanation := "Grammatical preposition." }
        | NOUN .obl
          | NOUN "committee" => model first := distinct.committee => { explanation := "First member." }
          | CCONJ "and"
          | NOUN "committee" .conj => model second := distinct.committee => { explanation := "Same category, independent occurrence." }

formalized_article relatedFixture retained_from .enactedinitial where
  | S forced source 2 "1"
    | NOUN "authority " .nsubj => model authority : ObjectId := ⟨"fixture.related.authority"⟩ => { explanation := "Actual governing participant." }
    | VERB
      | VERB "forces " => model force : ObjectId := ⟨"fixture.related.force"⟩ => { explanation := "Governing event." }
      | S .ccomp
        | NOUN "citizen " .nsubj => model citizen : ObjectId := ⟨"fixture.related.citizen"⟩ => { explanation := "Independent complement participant." }
        | VERB
          | VERB
            | VERB "accepts " => model accept : ObjectId := ⟨"fixture.related.accept"⟩ => { explanation := "First actual choice." }
            | NOUN "practice" .obj => model object : ObjectId := ⟨"fixture.related.practice"⟩ => { explanation := "Object." }
          | CCONJ " or "
          | VERB .conj
            | VERB "rejects " => model reject : ObjectId := ⟨"fixture.related.reject"⟩ => { explanation := "Second actual choice." }
            | NOUN "practice" .obj => model otherObject := forced.object => { explanation := "Same object, independent predicate." }
  | S discriminatory source 2 "2"
    | NOUN "authority " .nsubj => model authority := forced.authority => { explanation := "Actual governing participant." }
    | VERB
      | VERB "targets " => model target : ObjectId := ⟨"fixture.related.target"⟩ => { explanation := "Governing event." }
      | NOUN .obj
        | NOUN
          | VERB .adjunction .acl
            | VERB "accepting " => model accept := forced.accept => { explanation := "First relative qualification." }
            | NOUN "practice " .obj => model object := forced.object => { explanation := "Actual relative object." }
          | NOUN "citizen" => model citizen := forced.citizen => { explanation := "First actual target." }
        | CCONJ " or "
        | NOUN .conj
          | VERB .adjunction .acl
            | VERB "rejecting " => model reject := forced.reject => { explanation := "Other relative qualification." }
            | NOUN "practice " .obj => model otherObject := forced.object => { explanation := "Actual relative object." }
          | NOUN "citizen" => model otherCitizen := forced.citizen => { explanation := "Same kind, distinct source target." }

  | S repeated source 2 "3"
    | NOUN "authority " .nsubj => model authority := forced.authority => { explanation := "Actual governing participant." }
    | VERB
      | VERB "forces " => model force := forced.force => { explanation := "Same event meaning in this source." }
      | S .ccomp
        | NOUN "citizen " .nsubj => model citizen := forced.citizen => { explanation := "Independent complement participant." }
        | VERB
          | VERB
            | VERB "accepts " => model first := forced.accept => { explanation := "First actual occurrence." }
            | NOUN "practice" .obj => model object := forced.object => { explanation := "Object." }
          | CCONJ " or "
          | VERB .conj
            | VERB "accepts " => model second := forced.accept => { explanation := "Same action identity, different source." }
            | NOUN "practice" .obj => model otherObject := forced.object => { explanation := "Same object, different occurrence." }

private def pin (key : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (number,paragraph,text) ←
    if key == fixture.key `distinct then some (1,"1","bodychairreportstocommitteeandcongress")
    else if key == fixture.key `duplicate then some (1,"2","bodychairreportstocommitteeandcommittee")
    else if key == relatedFixture.key `forced then some (2,"1","authority forces citizen accepts practice or rejects practice")
    else if key == relatedFixture.key `discriminatory then some (2,"2","authority targets accepting practice citizen or rejecting practice citizen")
    else if key == relatedFixture.key `repeated then some (2,"3","authority forces citizen accepts practice or accepts practice")
    else none
  let ordinal ← paragraph.toNat?
  return ⟨key,⟨"fixture","predicate-events",number,[ordinal]⟩,.paragraph paragraph,
    LawSource.SourceText.inEdition ref number paragraph text⟩

private def database := (registry editionFamily.reference? (fun key ref => do
  let actual ← editionFamily.reference? .enactedinitial
  guard (actual == ref)
  pin key .enactedinitial) pin [fixture,relatedFixture]).toOption

private def reading {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) : Interpretation.Reading LawSource.SourceText :=
  {source := s.record.site.source, methods := [.literal],
    conclusion := "Actual source event.", scopeNote := "Only selected source."}

private def body : ObjectId := ⟨"fixture.body"⟩
private def chair : ObjectId := ⟨"fixture.chair"⟩
private def report : ObjectId := ⟨"fixture.report"⟩
private def committee : ObjectRef := .category ⟨"fixture.bodies"⟩ ⟨"fixture.committee"⟩
private def congress : ObjectRef := .category ⟨"fixture.bodies"⟩ ⟨"fixture.congress"⟩
private def authority : ObjectId := ⟨"fixture.related.authority"⟩
private def citizen : ObjectId := ⟨"fixture.related.citizen"⟩
private def force : ObjectId := ⟨"fixture.related.force"⟩
private def accept : ObjectId := ⟨"fixture.related.accept"⟩
private def reject : ObjectId := ⟨"fixture.related.reject"⟩
private def target : ObjectId := ⟨"fixture.related.target"⟩

private def matter : ObjectId := ⟨"fixture.event"⟩
private def evidence (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText)
    (day : Nat) (actor : ObjectId) (answer : Bool) : RelationClaims.EvidenceAt Nat :=
  let roles : List (ObjectId × ObjectId) := [(⟨"role.owner"⟩,body),
    (⟨"role.actor"⟩,actor),(⟨"role.system"⟩,⟨"fixture.bodies"⟩),
    (⟨"role.kind"⟩,⟨"fixture.committee"⟩),(⟨"role.event"⟩,matter)]
  let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun k => roles.lookup k,⟨matter,[],[⟨matter,report,answer,⟨fun t => t == 20260101⟩,.recorded reading.source⟩]⟩⟩
  ⟨day,[⟨report,[reading],[]⟩],[row],fun _ _ => true⟩

private def facts (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText)
    (day : Nat) (actor : ObjectId) (candidate : ObjectRef)
    (paths : List UD.DepRel := [.nmod]) (answer : Bool := true) : PredicateEventCase Nat where
  evidence := evidence reading day actor answer
  sourceRoles := [
    ⟨⟨"role.owner"⟩,[.argument .nsubj paths],.identity⟩,
    ⟨⟨"role.actor"⟩,[.subject],.identity⟩,
    ⟨⟨"role.system"⟩,[.argumentMember .obl candidate],.system⟩,
    ⟨⟨"role.kind"⟩,[.argumentMember .obl candidate],.kind⟩]
  observedRoles := [(⟨"role.event"⟩,matter)]

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `distinct) .enactedinitial).toOption
  let field ← (query s `distinct.report).toOption
  let frame ← (field.cursor.predicateContentFor none).toOption
  let r := reading s
  return frame.eventAnswer (facts r 20260101 chair committee) == some true &&
    frame.eventAnswer (facts r 20260101 chair committee [.nmod] false) == some false &&
    frame.eventAnswer (facts r 20260102 chair committee) == none &&
    frame.eventAnswer (facts r 20260101 ⟨"wrong.actor"⟩ committee) == none &&
    frame.eventAnswer (facts r 20260101 chair committee [.compound]) == none &&
    frame.eventAnswer (facts r 20260101 chair congress) == none &&
    frame.eventAnswer (facts r 20260101 chair (.category ⟨"wrong.system"⟩ ⟨"fixture.committee"⟩)) == none).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (fixture.key `duplicate) .enactedinitial).toOption
  let field ← (query s `duplicate.report).toOption
  let frame ← (field.cursor.predicateContentFor none).toOption
  let [oblique] := frame.obliques | none
  let (_,actual) ← oblique.adposition .obl
  let members ← actual.nominalSelections.toOption
  let refs ← members.mapM (fun m => m.head.objectReference.toOption)
  return members.length == 2 && refs == [committee,committee] &&
    (members.map (·.head.id)).eraseDups.length == 2 &&
    frame.eventAnswer (facts (reading s) 20260101 chair committee) == none).getD false

private def relatedEventRole : ObjectId := ⟨"role.related.event"⟩
private def relatedActorRole : ObjectId := ⟨"role.related.actor"⟩
private def relatedTargetRole : ObjectId := ⟨"role.related.target"⟩
private def relatedBranchRole : ObjectId := ⟨"role.related.branch"⟩
private def wrongRelated : ObjectId := ⟨"fixture.related.wrong"⟩

private def relatedEvidence (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText)
    (action actor target event : ObjectId) : RelationClaims.EvidenceAt Nat :=
  let row := fun branch answer =>
    let roles := [(relatedActorRole, actor), (relatedTargetRole, target),
      (relatedBranchRole, branch), (relatedEventRole, event)]
    (⟨fun k => roles.lookup k, ⟨matter,[],[⟨matter,action,answer,⟨fun t => t == 20260101⟩,.recorded reading.source⟩]⟩⟩ :
      RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText)
  ⟨20260101,[⟨action,[reading],[]⟩],[row accept true,row reject false],fun _ _ => true⟩

private def relatedCase (reading : Interpretation.Reading LawSource.SourceText)
    (action actor target event : ObjectId) (nominal : Bool) : PredicateEventCase Nat where
  evidence := relatedEvidence reading action actor target event
  sourceRoles := [⟨relatedActorRole,[.governing .subject],.identity⟩,
    ⟨relatedTargetRole,[if nominal then .qualifiedMember else .branch .subject],.identity⟩,
    ⟨relatedBranchRole,[.branch .predicate],.identity⟩]
  observedRoles := [(relatedEventRole,matter)]
  predicate := some action

#guard database.any fun db =>
  [`forced,`discriminatory,`repeated].all fun n =>
    (db.atEdition (relatedFixture.key n) .enactedinitial).isOk

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (relatedFixture.key `forced) .enactedinitial).toOption
  let hit ← (query s `forced.force).toOption
  let p ← (hit.cursor.predicateContentFor none).toOption
  let observe := fun actor target event => (p.observeRelatedEvents
    (relatedCase (reading s) force actor target event false) relatedEventRole .ccomp).toOption
  let rows ← observe authority citizen matter
  let branches := rows.map Prod.fst
  return rows.map Prod.snd == [.established,.negated] &&
    (branches.map (·.branch.predicate.id)).eraseDups.length == 2 &&
    branches.all (fun row => row.branch.subject.any (fun c =>
      c.nominalHead.toOption.any (fun h => h.objectId.toOption == some citizen))) &&
    [observe wrongRelated citizen matter,observe authority wrongRelated matter,
     observe authority citizen wrongRelated].all (fun rows =>
      rows.any (fun rs => rs.map Prod.snd == [.undetermined,.undetermined]))).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (relatedFixture.key `discriminatory) .enactedinitial).toOption
  let hit ← (query s `discriminatory.target).toOption
  let p ← (hit.cursor.predicateContentFor none).toOption
  let rows ← (p.observeRelatedEvents
    (relatedCase (reading s) target authority citizen matter true) relatedEventRole .obj).toOption
  return rows.map Prod.snd == [.established,.negated] &&
    (rows.filterMap (fun (r,_) => r.member.map (·.id))).eraseDups.length == 2).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (relatedFixture.key `repeated) .enactedinitial).toOption
  let hit ← (query s `repeated.force).toOption
  let p ← (hit.cursor.predicateContentFor none).toOption
  let facts := relatedCase (reading s) force authority citizen matter false
  let rows ← (p.observeRelatedEvents facts relatedEventRole .ccomp).toOption
  let first ← rows.head?
  -- A caller cannot hide an actual competing occurrence by submitting
  -- only one branch twice.
  let duplicate ← (p.observeRelatedProjections facts relatedEventRole .ccomp
    [first.1,first.1]).toOption
  return rows.map Prod.snd == [.undetermined,.undetermined] &&
    (rows.map (fun (r,_) => r.branch.predicate.id)).eraseDups.length == 2 &&
    duplicate == [.undetermined,.undetermined]).getD false

#guard (show Option Bool from do
  let db ← database
  let s ← (db.atEdition (relatedFixture.key `forced) .enactedinitial).toOption
  let hit ← (query s `forced.force).toOption
  let p ← (hit.cursor.predicateContentFor none).toOption
  let branches ← (p.relatedEvents .ccomp).toOption
  let first ← branches.head?
  let facts := relatedCase (reading s) force authority citizen matter false
  return (p.observeRelatedProjections facts relatedEventRole .ccomp [first,first]).toOption ==
    some [.established,.established]).getD false

end NativePredicateEvents

namespace IndependentOrientation
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
edition_family for registered "fixture.orientation" titled "Synthetic observed association" where
  enacted ("initial",20260101)
formalized_article sample retained_from .enactedinitial where
  | S statement source 27 "9"
    | NOUN "A" .nsubj => model first : ObjectId := ⟨"fixture.A"⟩
    | ADP .adjunction .obl
      | ADP "with"
      | NOUN "B" .obl => model second : ObjectId := ⟨"fixture.B"⟩
    | VERB
      | VERB "agrees" => model action : ObjectId := ⟨"fixture.agreement"⟩
      | NOUN "jointly" .obl => model orientation : CnLaw.Syntax.RelationClaims.Orientation := .symmetric
  | S unmarked source 27 "10"
    | NOUN "A" .nsubj => model first : ObjectId := ⟨"fixture.A"⟩
    | ADP .adjunction .obl
      | ADP "with"
      | NOUN "B" .obl => model second : ObjectId := ⟨"fixture.B"⟩
    | VERB "agrees" => model action : ObjectId := ⟨"fixture.agreement"⟩

private def pin (k : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (n,text) ← if k == sample.key `statement then some (9,"AwithBagreesjointly")
    else if k == sample.key `unmarked then some (10,"AwithBagrees") else none
  return ⟨k,⟨"hypothetical","fixture-digest",27,[n]⟩,.paragraph (toString n),
    LawSource.SourceText.inEdition ref 27 (toString n) text⟩

private def check : Bool := (show Option Bool from do
  let db ← (registry editionFamily.reference? (fun k r => do
    guard (editionFamily.reference? .enactedinitial == some r)
    pin k .enactedinitial) pin [sample]).toOption
  let s ← (db.atEdition (sample.key `statement) .enactedinitial).toOption
  let action ← (query s `statement.action).toOption
  let frame ← (action.cursor.predicateContentFor none).toOption
  let actual : OrientedRelation s ← frame.orientedRelation.toOption
  let a ← (query s `statement.first).toOption
  let b ← (query s `statement.second).toOption
  let marker ← (query s `statement.orientation).toOption
  let otherHead ← actual.complement.nominalHead.toOption
  guard (actual.subjectSource.id == a.id && otherHead.id == b.id &&
    actual.marker.id == marker.id && actual.predicate.id == action.id && frame.modal.isNone)
  let facts (forward reverse : FactStatus) (subject verb target : ObjectId) : FactStatus :=
    if verb != actual.relation then .undetermined
    else if subject == actual.subject && target == actual.reference then forward
    else if subject == actual.reference && target == actual.subject then reverse
    else .undetermined
  guard (actual.assess (facts .established .undetermined) == .established &&
    actual.assess (facts .undetermined .established) == .established &&
    actual.assess (facts .established .negated) == .undetermined &&
    actual.assess (facts .undetermined .undetermined) == .undetermined)
  let negative ← (db.atEdition (sample.key `unmarked) .enactedinitial).toOption
  let verb ← (query negative `unmarked.action).toOption
  let p ← (verb.cursor.predicateContentFor none).toOption
  return p.orientedRelation.toOption.isNone).getD false
#guard check
end IndependentOrientation

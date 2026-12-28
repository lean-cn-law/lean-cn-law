import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases

namespace NativePredicateEvents
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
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

private def matter : ObjectId := ⟨"fixture.event"⟩
private def evidence (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText)
    (day : Nat) (actor : ObjectId) (answer : Bool) : RelationClaims.EvidenceAt Nat :=
  let roles : List (ObjectId × ObjectId) := [(⟨"role.owner"⟩,distinct.owner),
    (⟨"role.actor"⟩,actor),(⟨"role.system"⟩,⟨"fixture.bodies"⟩),
    (⟨"role.kind"⟩,⟨"fixture.committee"⟩),(⟨"role.event"⟩,matter)]
  let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun k => roles.lookup k,⟨matter,[],[⟨matter,distinct.report,answer,⟨fun t => t == 20260101⟩,.recorded reading.source⟩]⟩⟩
  ⟨day,[⟨distinct.report,[reading],[]⟩],[row],fun _ _ => true⟩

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

#guard
  let r := distinct.model.reading
  distinct.event.query.evaluate (facts r 20260101 distinct.chair distinct.committee) == some true &&
    distinct.event.query.evaluate (facts r 20260101 distinct.chair distinct.committee [.nmod] false) == some false &&
    distinct.event.query.evaluate (facts r 20260102 distinct.chair distinct.committee) == none &&
    distinct.event.query.evaluate (facts r 20260101 ⟨"wrong.actor"⟩ distinct.committee) == none &&
    distinct.event.query.evaluate (facts r 20260101 distinct.chair distinct.committee [.compound]) == none &&
    distinct.event.query.evaluate (facts r 20260101 distinct.chair distinct.congress) == none &&
    distinct.event.query.evaluate (facts r 20260101 distinct.chair (.category ⟨"wrong.system"⟩ ⟨"fixture.committee"⟩)) == none

#guard
  let r := duplicate.model.reading
  (duplicate.event.memberBindingsAt? .obl).any (fun members =>
    members.length == 2 && (members.map (·.source)).eraseDups.length == 2) &&
    duplicate.event.query.evaluate (facts r 20260101 duplicate.chair duplicate.first) == none

-- Actual complementary and restrictive predicate branches share the dated
-- named-role event query, not positional evidence from another occurrence.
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
  ⟨20260101,[⟨action,[reading],[]⟩],[row forced.accept true,row forced.reject false],fun _ _ => true⟩

private def relatedCase (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText)
    (action actor target event : ObjectId) (nominal : Bool) : NativePredicateObservationCase :=
  let evidence : PredicateEventCase Nat := {
    evidence := relatedEvidence reading action actor target event
    sourceRoles := [⟨relatedActorRole,[.governing .subject],.identity⟩,
      ⟨relatedTargetRole,[if nominal then .qualifiedMember else .branch .subject],.identity⟩,
      ⟨relatedBranchRole,[.branch .predicate],.identity⟩]
    observedRoles := [(relatedEventRole,matter)]
    predicate := some action }
  ({ party := forced.authority, scope := .established,
     context := fun _ _ _ => .established, performed := fun _ _ => .undetermined,
     qualification := fun _ _ _ => .undetermined,
     selector := fun _ => .dependency (if nominal then .obj else .ccomp) } : NativePredicateObservationCase).withRelatedEvents
       evidence relatedEventRole

private def relatedReports (source : NativeSentenceSource) (facts : NativePredicateObservationCase) :
    Option (List SourcePredicateBranchReport) := do
  let rows ← (source.predicateObservations facts).toOption
  return rows.flatMap fun row => row.complements ++ row.targets.flatMap (·.predications)

#guard (relatedFixture.nativeSourcesAt .enactedinitial).length == 3
#guard (relatedFixture.nativeSourcesAt .enactedinitial).head?.any fun source =>
  let observe := fun actor target event => relatedReports source
    (relatedCase source.reading forced.force actor target event false)
  (observe forced.authority forced.citizen matter).any (fun report =>
    report.map (·.observation) == [.established,.negated] &&
    (report.map (·.source.predicate.headSource)).eraseDups.length == 2 &&
    report.all (fun row => row.source.predicate.subjectBinding?.any (·.value == some forced.citizen))) &&
  [observe wrongRelated forced.citizen matter,
   observe forced.authority wrongRelated matter,
   observe forced.authority forced.citizen wrongRelated].all (fun report =>
    report.any (fun rows => rows.map (·.observation) == [.undetermined,.undetermined]))
#guard (relatedFixture.nativeSourcesAt .enactedinitial)[1]?.any fun source =>
  (relatedReports source (relatedCase source.reading discriminatory.target
    forced.authority forced.citizen matter true)).any fun rows =>
      rows.map (·.observation) == [.established,.negated] &&
      (rows.filterMap (fun row => row.source.target.map (·.headBinding.source))).eraseDups.length == 2

-- Equal event roles at different actual source paths cannot identify one
-- branch. Neither occurrence may reuse the other one's evidence record.
#guard (relatedFixture.nativeSourcesAt .enactedinitial)[2]?.any fun source =>
  (relatedReports source (relatedCase source.reading repeated.force
    forced.authority forced.citizen matter false)).any fun rows =>
      rows.map (·.observation) == [.undetermined,.undetermined] &&
      (rows.map (·.source.predicate.headSource)).eraseDups.length == 2

-- A shared projection of the same actual branch is still one event.
-- This is distinct from the two physically separate occurrences above.
#guard (relatedFixture.nativeSourcesAt .enactedinitial).head?.any fun source => Id.run do
  let some frames := source.predicateFrames? | return false
  let [governing] := frames | return false
  let some argument := governing.argumentAt? .ccomp | return false
  let some frames := source.tree.argumentPredicateFrames? argument | return false
  let some first := frames.head? | return false
  let branch : SourceRelatedPredicateBranch := ⟨argument.source,.ccomp,none,none,first⟩
  let event : PredicateEventCase Nat := {
    evidence := relatedEvidence source.reading forced.force forced.authority forced.citizen matter
    sourceRoles := [⟨relatedActorRole,[.governing .subject],.identity⟩,
      ⟨relatedTargetRole,[.branch .subject],.identity⟩,⟨relatedBranchRole,[.branch .predicate],.identity⟩]
    observedRoles := [(relatedEventRole,matter)] }
  return event.observeRelated relatedEventRole governing [branch,branch] == [.established,.established]

end NativePredicateEvents

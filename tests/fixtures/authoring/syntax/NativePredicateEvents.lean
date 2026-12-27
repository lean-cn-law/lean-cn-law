import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Query.SourceQueries.BranchEvents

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

end NativePredicateEvents

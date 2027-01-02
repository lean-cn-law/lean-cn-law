import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.SourceQueries
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace RetainedQualifiedAlternatives
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "retained-qualified-alternatives" titled "Retained restrictive predicates" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S route source 1 "1" ({ conclusion := "Restricted alternatives.", scopeNote := "Only selected edition.", value := some areas })
    | NOUN as areas : (List SourceNominalMember)
      | NOUN "province" => model province : ObjectId := ⟨"fixture.province"⟩ => {explanation := "Unqualified alternative."}
      | CCONJ "or"
      | NOUN .conj
        | NOUN "city" => model city : ObjectId := ⟨"fixture.city"⟩ => {explanation := "Actual kind."}
        | VERB .adjunction .acl .not .all
          | ADV "not", {explanation := "Local relative negation."}
          | VERB "establishing" => model establish : ObjectId := ⟨"fixture.establish"⟩ => {explanation := "Actual action."}
          | NOUN "districts" .obj retained_from .enactedinitial through .enactedinitial =>
              model districts : ObjectId := ⟨"fixture.districts"⟩ => {explanation := "Earlier required object."}
          | NOUN "wards" .obj retained_from .amendedlater =>
              model wards : ObjectId := ⟨"fixture.wards"⟩ => {explanation := "Revised required object."}
          | PART "which", {explanation := "Relative marker."}

private def facts (observed : ObjectId) (s : FactStatus) : QualifiedNominalSelectionCase where
  candidate := route.city
  member head kind := FactStatus.ofBool (head.value == some kind)
  modifier _ _ _ := .undetermined
  predicate _ frame _ := if frame.predicate == some route.establish && frame.membersAt? .obj == some [observed]
    then s else .undetermined

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  [FactStatus.established,.negated,.undetermined].all fun status =>
    (route.areas.queryAt edition).any (fun query =>
      (query.evaluate (facts (if edition == .enactedinitial then route.districts else route.wards) status)).toOption.any
        (fun rows => rows.map QualifiedNominalSelectionReport.status == [.negated,status.not]))
#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (route.areas.queryAt edition).any (fun query =>
    (query.evaluate (facts (if edition == .enactedinitial then route.wards else route.districts) .established)).toOption.any
      (fun rows => rows.map QualifiedNominalSelectionReport.status == [.negated,.undetermined]))
-- Native article selection uses only the requested edition.
#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  match fixture.nativeSourcesAt edition, route.queryAt edition with
  | [source], some query =>
    source.reading.source == query.reading.source &&
    source.tree.matchesReading source.reading &&
    source.tree.components.map (·.text) == query.tree.components.map (·.text)
  | _, _ => false

end RetainedQualifiedAlternatives

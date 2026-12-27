import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.SourceQueries
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace QualifiedAlternatives
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "qualified-alternatives" titled "Restrictive nominal alternatives" where
  enacted ("initial",20260101)
formalized_article fixture retained_from .enactedinitial where
  | S route source 1 "1"
    | NOUN as areas : (List SourceNominalMember)
      | NOUN "province" => model province : ObjectId := ⟨"fixture.province"⟩ => {explanation := "Unrestricted kind."}
      | CCONJ "or"
      | NOUN .conj
        | NOUN "city" => model firstCity : ObjectId := ⟨"fixture.city"⟩ => {explanation := "First occurrence."}
        | VERB .adjunction .acl
          | VERB "establishing" => model establish : ObjectId := ⟨"fixture.establish"⟩ => {explanation := "Actual action."}
          | NOUN "districts" .obj => model districts : ObjectId := ⟨"fixture.districts"⟩ => {explanation := "Actual object."}
          | PART "which", {explanation := "Relative marker."}
      | CCONJ "or"
      | NOUN .conj
        | NOUN "city" => model secondCity := route.firstCity => {explanation := "Same kind, distinct occurrence."}
        | VERB .adjunction .acl .not .all
          | ADV "not", {explanation := "Negation of this relative predicate only."}
          | VERB "establishing" => model secondEstablish := route.establish => {explanation := "Same action, different occurrence."}
          | NOUN "districts" .obj => model secondDistricts := route.districts => {explanation := "Actual object."}
          | PART "which", {explanation := "Relative marker."}
          , {description := "Negates the entire relative clause."}

private def facts (kind : ObjectId) (districtStatus : FactStatus) : QualifiedNominalSelectionCase where
  candidate := kind
  member h k := FactStatus.ofBool (h.value == some k)
  modifier _ _ _ := .undetermined
  predicate group frame _ :=
    if frame.predicate == some route.establish && frame.membersAt? .obj == some [route.districts] &&
      (group.target.declaration == ``route.firstCity || group.target.declaration == ``route.secondCity)
    then districtStatus else .undetermined

#guard [FactStatus.established,.negated,.undetermined].all fun status =>
  (route.areas.query.evaluate (facts route.firstCity status)).toOption.any (fun reports =>
    reports.map (·.status) == [.negated,status,status.not] &&
    reports.map (·.member.declaration) == [``route.province,``route.firstCity,``route.secondCity])
#guard [FactStatus.established,.negated,.undetermined].all fun status =>
  (route.areas.query.evaluate (facts route.province status)).toOption.any (fun reports =>
    reports.map (·.status) == [.established,.negated,.negated])
#guard
  let original := route.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``route.secondDistricts then node.withDependency .obl else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    (({ route.areas.query with originCertificate := none, tree := changed }).evaluate (facts route.firstCity .negated)).toOption.any
      (fun (reports : List QualifiedNominalSelectionReport) => List.map QualifiedNominalSelectionReport.status reports == [FactStatus.negated,FactStatus.negated,FactStatus.undetermined])
end QualifiedAlternatives

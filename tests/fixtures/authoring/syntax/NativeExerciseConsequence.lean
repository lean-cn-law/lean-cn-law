import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeExerciseConsequence
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "native-exercise-consequence" titled "Authorized exercise and its consequence" where
  enacted ("initial", 20260101)
formalized_article fixture retained_from .enactedinitial where
  | S activity source 1 "1"
    | NOUN "agency" .nsubj => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Actual actor." }
    | VERB as conduct
      | VERB as exercise
        | AUX "may" .aux => model modality : NKind := .power => { explanation := "Authority, not performance." }
        | ADP .adjunction .obl
          | ADP "under" => model authorityBasis : NormativeBasis := .sourceRequired => { explanation := "Actual legal authority." }
          | NOUN .obl
            | NOUN "statute" .nmod => model statute : ObjectId := ⟨"fixture.statute"⟩ => { explanation := "Actual instrument." }
            | NOUN "provision" => model provision : ObjectId := ⟨"fixture.provision"⟩ => { explanation := "Actual provision." }
        | VERB "perform" => model perform : ObjectId := ⟨"fixture.perform"⟩ => { explanation := "Implementation event." }
        | VERB .xcomp
          | VERB "inspect" => model inspect : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "First action." }
          | CCONJ "or" .any
          | VERB "audit" .conj => model audit : ObjectId := ⟨"fixture.audit"⟩ => { explanation := "Second action." }
      | CCONJ "and" => model trigger : NormativeTrigger := (.authorizedExercise .duty) =>
          { explanation := "The duty follows established exercise, not mere authority." }
      | VERB .conj
        | VERB "record" => model record : ObjectId := ⟨"fixture.record"⟩ => { explanation := "Consequence conduct." }
        | NOUN "report" .obj => model report : ObjectId := ⟨"fixture.report"⟩ => { explanation := "Consequence object." }

private def evidence (allowed performed : ObjectId) (proof : FactStatus) : AuthorizedExerciseCase :=
  ⟨.established, activity.agency, fun _ _ => .undetermined,
    fun l p action => if l == activity.statute && p == activity.provision && action == allowed then .established else .negated,
    fun _ => .established,
    fun event action => if event == activity.perform && action == performed then proof else .negated⟩

#guard [activity.inspect, activity.audit].all fun allowed =>
  [activity.inspect, activity.audit].all fun performed =>
    [FactStatus.established, .negated, .undetermined].all fun proof =>
      (activity.conduct.query.evaluate (evidence allowed performed proof)).toOption.any fun result =>
        result.exercise.kind == .power && result.exercise.authorized == .established &&
        result.kind == .duty && result.predicate == activity.record && result.target == activity.report &&
        result.due == (if allowed == performed then proof else .negated)

#guard
  let query := activity.conduct.query
  let exercise := activity.exercise.query
  let facts := evidence activity.inspect activity.inspect .established
  let tree : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``activity.trigger then
      node.annotate (fun cat => {cat with payloads := cat.payloads.map (fun binding => {binding with meaning := none})})
    else node
  query.tree.components.map (·.text) == tree.components.map (·.text) &&
    ({query with originCertificate := none, tree := tree}.evaluate facts).toOption.isNone &&
    (tree.predicateFramesFor? ``activity.conduct).any (fun frames =>
      ({query with originCertificate := none, tree := tree, value := frames}.evaluate facts).toOption.isNone) &&
    ({exercise with originCertificate := none, tree := tree}.evaluate facts).toOption.any (fun (result : AuthorizedExerciseConclusion) => result.authorized == FactStatus.established)

end NativeExerciseConsequence

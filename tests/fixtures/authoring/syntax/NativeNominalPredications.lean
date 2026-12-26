import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeNominalPredications
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "native-nominal-predication" titled "Native nominal predication" where
  enacted ("initial", 20260101)
formalized_article predicationFixture retained_from .enactedinitial where
  | S eligibility source 1 "1" model rule := eligibility.kind
    | NOUN .nsubj condition head
      | VERB .adjunction .acl
        | ADJ "joint" .advmod => model joint : ObjectId := ⟨"fixture.joint"⟩ => { explanation := "Actual manner." }
        | ADV "lawfully" .advmod => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Actual additional qualification." }
        | VERB "operate" => model operation : ObjectId := ⟨"fixture.operation"⟩ => { explanation := "Actual qualifying action." }
        | PART "which", { explanation := "Relative clause marker." }
      | NOUN "enterprise" => model head : ObjectId := ⟨"fixture.enterprise"⟩ => { explanation := "Actual governed member." }
    | VERB "comply" => model kind : NKind := .duty => { explanation := "Actual obligation." }

#guard (eligibility.syntax.qualifiedNominalAt `head) == some
  (eligibility.head, [eligibility.operation, eligibility.joint, eligibility.lawful])
#guard [FactStatus.established, .negated, .undetermined].all fun status =>
  (eligibility.rule.query.evaluate (⟨.established, {
    participant := ⟨"fixture.party"⟩
    unqualified := fun _ _ => .established
    qualified := fun _ subject facet =>
      if subject != eligibility.head then .negated
      else if facet == eligibility.operation then status else .established
  }⟩ : RuleCase QualifiedNominalEvidence)).toOption.map (·.status) == some status
#guard
  let altered : ClauseTree ReviewTypeBinding := eligibility.syntax.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``eligibility.joint then node.withDependency .obj else node
  altered.components.map (·.text) == eligibility.syntax.components.map (·.text) &&
    (altered.qualifiedNominalAt `head).isNone
#guard
  let altered : ClauseTree ReviewTypeBinding := eligibility.syntax.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``eligibility.joint then node.withObjectBinding none else node
  altered.components.map (·.text) == eligibility.syntax.components.map (·.text) &&
    (altered.qualifiedNominalAt `head).isNone
end NativeNominalPredications
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

open Lean Elab Command CnLaw CnLaw.LegalModel CnLaw.Objects

-- No full-model imports can silently satisfy this test.
run_cmd do
  let env ← getEnv
  for absent in [`CnLaw.LegalModel.TemporalProperty,
      `CnLaw.Objects.TemporalObjectRelation, `CnLaw.LegalModel.ContextualClassification,
      `CnLaw.LegalModel.candidateAtRetainedSource?] do
    if env.contains absent then throwError "unexpected heavy author-side declaration {absent}"
  for present in [`CnLaw.LegalModel.TemporalConcept, `CnLaw.LegalModel.ReviewScopeFacet,
      `CnLaw.LegalModel.RelationalNormEffect, `CnLaw.Objects.RelationClaims.Category.personRef] do
    unless env.contains present do throwError "missing canonical source type {present}"

example (key : ObjectId) : (TemporalConcept.mk key []).id = key := rfl
example : (RelationalNormEffect.mk .right (some .existential)).distribution =
    some .existential := rfl
example : RelationClaims.Category.personRef =
    .category RelationClaims.identitySystem RelationClaims.Category.person := rfl
#guard ({ label := "fixture", description := "exact" } : ReviewScopeFacet).description == "exact"

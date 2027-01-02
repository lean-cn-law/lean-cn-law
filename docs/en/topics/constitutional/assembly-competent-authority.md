# Determination of the competent authority: Assembly Law Art. 6

[中文](../../../topics/constitutional/assembly-competent-authority.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Assembly/CompetentAuthority.lean) · [Mapping shard](../../mapping/constitutional/assembly-competent-authority.md)

Article 6 of the Law on Assemblies, Processions and Demonstrations designates the competent authority generally as the city/county public security bureau or urban branch of the place of holding, and for cross-district routes as the common superior public security organ.

## Source and scope

- PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27).
- The clauses are modeled separately and share the complete quotation of Art. 6.
- Not included: specific findings on locality, route districts/counties and common superior organ.

## Boundary checked by the model

- **General case**: place belongs to city/county public security bureau or urban branch ∧ that organ is the competent authority.
- **Cross-district case**: route crosses two or more districts or counties ∧ common superior public security organ is the competent authority.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"City/county public security bureau or urban public security branch"**: correspondence with current police organisation.
2. **"Common superior public security organ"**: rule for determining the common superior.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 6 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.Assembly.CompetentAuthority`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CompetentAuthority.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

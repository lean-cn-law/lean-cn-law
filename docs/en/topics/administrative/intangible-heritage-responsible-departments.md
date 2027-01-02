# Responsibilities of culture departments and other departments: Intangible Cultural Heritage Law Art. 7

[中文](../../../topics/administrative/intangible-heritage-responsible-departments.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/IntangibleHeritage/ResponsibleDepartments.lean) · [Mapping shard](../../mapping/administrative/intangible-heritage-responsible-departments.md)

Article 7 of the Intangible Cultural Heritage Law provides for the protection and preservation responsibilities of the State Council and local culture departments, and of other relevant departments of county-level and above governments within their scope of duties.

## Source and scope

- PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on competent departments, scope of duties and matters handled.

## Boundary checked by the model

- **Art. 7(1)**: State Council culture department responsible nationally ∧ county-level and above local culture departments responsible in their jurisdictions.
- **Art. 7(2)**: other relevant departments of county-level and above governments ∧ responsible within their duties.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"State Council culture department"**: current name and powers.
2. **"Other relevant departments"**: scope and division of duties.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 7 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ResponsibleDepartments`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ResponsibleDepartments.lean --check-downstream`: 12 candidates (12 valid, 0 invalid), 12/12 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

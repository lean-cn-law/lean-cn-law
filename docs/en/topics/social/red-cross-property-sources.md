# Main sources of Red Cross property: Red Cross Law Art. 17

[中文](../../../topics/social/red-cross-property-sources.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/PropertySources.lean) · [Mapping shard](../../mapping/social/red-cross-property-sources.md)

Article 17 of the Red Cross Law lists five main sources of Red Cross property: member dues; domestic and foreign donations; income from movable and immovable property; government appropriations; and other lawful income.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- Does not duplicate existing `RedCrossSociety` modules.
- Not included: specific findings on the nature and source of each income.

## Boundary checked by the model

- **Art. 17**: holds if any of the five sources holds; negated when all five are negated.

## Examples and boundaries

- Holds if any one holds; negated when all five are negated; undetermined when partly undetermined with none established.

## Questions for legal review

1. **"Other lawful income"**: scope of the residual category.
2. **"Domestic and foreign donations"**: acceptance procedure and use restrictions.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 17 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.PropertySources`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/PropertySources.lean --check-downstream`: 18 candidates (18 valid, 0 invalid), 18/18 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

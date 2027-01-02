# Prohibitory protection of Red Cross property: Red Cross Law Art. 25

[中文](../../../topics/social/red-cross-property-protection.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/PropertyProtection.lean) · [Mapping shard](../../mapping/social/red-cross-property-protection.md)

Article 25 of the Red Cross Law prohibits any organisation or individual from privately distributing, misappropriating, withholding or embezzling Red Cross property.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- Does not duplicate existing `RedCrossSociety` modules.
- Not included: specific findings on private distribution, misappropriation, withholding and embezzlement.

## Boundary checked by the model

- **Art. 25**: holds when none of the four conducts occurs; negated when any occurs; undetermined when none occurs and some conducts are undetermined.

## Examples and boundaries

- Established when all four are negated; negated when any is established; undetermined when partly undetermined with none established.

## Questions for legal review

1. **"Privately distribute, misappropriate, withhold or embezzle"**: definitions and distinctions.
2. **"Any organisation and individual"**: liable subjects and enforcement.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 25 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.PropertyProtection`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/PropertyProtection.lean --check-downstream`: 14 candidates (14 valid, 0 invalid), 14/14 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

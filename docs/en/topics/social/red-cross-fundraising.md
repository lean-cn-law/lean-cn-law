# Lawful fundraising and Charity Law interface: Red Cross Law Art. 19

[中文](../../../topics/social/red-cross-fundraising.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/Fundraising.lean) · [Mapping shard](../../mapping/social/red-cross-fundraising.md)

Article 19 of the Red Cross Law provides that the Red Cross may conduct fundraising activities according to law, and that fundraising activities shall comply with the PRC Charity Law.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- The sentences are modeled separately and share the complete quotation of Art. 19.
- Not included: specific findings on fundraising, conformity to law and Charity Law compliance; "may conduct according to law" is discretionary.

## Boundary checked by the model

- **Art. 19 first sentence**: Red Cross conducts fundraising ∧ fundraising conforms to law.
- **Art. 19 second sentence**: fundraising occurs ∧ complies with the PRC Charity Law.

## Examples and boundaries

- Holds when both requirements hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"According to law"**: scope of laws and interface with the Charity Law.
2. **"Fundraising activity"**: public fundraising qualification and filing requirements.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 19 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.Fundraising`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Fundraising.lean --check-downstream`: 10 candidates (10 valid, 0 invalid), 10/10 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

# Definitions of fundamental principles, Geneva Conventions and Additional Protocols: Red Cross Law Art. 29

[中文](../../../topics/social/red-cross-definitions.md) · [Lean model](../../../../CnLaw/Semantics/Social/RedCrossSociety/Definitions.lean) · [Mapping shard](../../mapping/social/red-cross-definitions.md)

Article 29 of the Red Cross Law defines the fundamental principles of the International Red Cross and Red Crescent Movement, the Geneva Conventions, and their Additional Protocols.

## Source and scope

- PRC Red Cross Law (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).
- The paragraphs are modeled separately without duplication.
- Not included: specific findings on conference documents, the four conventions and the two protocols.

## Boundary checked by the model

- **Art. 29(1)**: 1986 movement Charter ∧ seven fundamental principles of humanity, impartiality, neutrality, independence, voluntary service, unity and universality.
- **Art. 29(2)**: four 1949-08-12 Geneva Conventions ratified by China ∧ the four listed conventions.
- **Art. 29(3)**: 1977-06-08 Additional Protocols acceded to by China ∧ the two listed protocols on international and non-international armed conflict.

## Examples and boundaries

- Holds when both requirements in each paragraph hold; negated when either is negated; undetermined when the rest hold and some condition is undetermined.

## Questions for legal review

1. **"Seven fundamental principles"**: official Chinese expression and interpretation.
2. **"Geneva Conventions"**: ratification instruments and scope.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 29 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Social.RedCrossSociety.Definitions`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/Definitions.lean --check-downstream`: 18 candidates (18 valid, 0 invalid), 18/18 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

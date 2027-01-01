# Legislative purpose: Patent Law Art. 1

[中文](../../../topics/civil-commercial/patent-legislative-purpose.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentLegislativePurpose.lean) · [Mapping shard](../../mapping/civil-commercial/patent-legislative-purpose.md)

Article 1 states the legislative purposes of the Patent Law: protecting patentees' rights, encouraging inventions, promoting their application, improving innovation capacity, and promoting scientific and technological progress and economic and social development.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: specific findings on realisation of the six legislative purposes.

## Boundary checked by the model

- **Art. 1**: protect patentees' legitimate rights ∧ encourage inventions ∧ promote application of inventions ∧ improve innovation capacity ∧ promote scientific and technological progress ∧ promote economic and social development.

## Examples and boundaries

- Holds where all six purposes hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **Justiciability of the purpose clause**: whether Art. 1 can independently serve as an interpretive or adjudicative basis.
2. **"Economic and social development"**: relation to competition policy and public interest limitations.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 1 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLegislativePurpose`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentLegislativePurpose.lean --check-downstream`: 21 candidates (21 valid, 0 invalid), 21/21 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

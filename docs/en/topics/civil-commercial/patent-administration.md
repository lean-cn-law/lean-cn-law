# Patent administration responsibilities: Patent Law Art. 3

[中文](../../../topics/civil-commercial/patent-administration.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministration.lean) · [Mapping shard](../../mapping/civil-commercial/patent-administration.md)

Article 3 has two paragraphs covering the national responsibilities of the State Council patent administration department and regional responsibilities of provincial-level management departments.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: exercise of duties, acceptance/examination and grant acts, and extent of administrative regions.

## Boundary checked by the model

- **Art. 3 para. 1**: State Council patent administration department manages national patent work ∧ uniformly accepts and examines applications ∧ grants patent rights according to law.
- **Art. 3 para. 2**: provincial-level patent management departments responsible for patent management ∧ responsibility within their administrative region.

## Examples and boundaries

- Para. 1 holds where all three hold; negated where any is negated; undetermined where any is undetermined.
- Para. 2 holds where both hold; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **"Manages national patent work"**: division of authority with local departments and information sharing.
2. **"Within their administrative region"**: jurisdiction over cross-regional patent violations and designated jurisdiction.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 3 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministration`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministration.lean --check-downstream`: 16 candidates (16 valid, 0 invalid), 16/16 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

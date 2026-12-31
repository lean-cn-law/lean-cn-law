# Effective date: Territorial Sea and Contiguous Zone Law Art. 17

[中文](../../../../topics/constitutional/territorial-sea-commencement.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/TerritorialSea/TerritorialSeaCommencement.lean) · [Mapping shard](../../../mapping/constitutional/territorial-sea-commencement.md)

Article 17 of the Law on the Territorial Sea and the Contiguous Zone provides that this Law takes effect on the date of promulgation.

## Source and scope

- PRC Law on the Territorial Sea and the Contiguous Zone (`cn_02_022`, adopted and effective 1992-02-25).
- Does not duplicate the existing `TerritorialSea` module.
- Not included: determining the date of promulgation or the effective date.

## Boundary checked by the model

- **Art. 17**: this Law takes effect on the date of promulgation.

## Examples and boundaries

- Single requirement: established / negated / undetermined.

## Questions for legal review

1. **"Date of promulgation"**: how that date is determined.
2. **"Takes effect"**: when legal effect begins.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 17 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Constitutional.TerritorialSea.TerritorialSeaCommencement`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/TerritorialSea/TerritorialSeaCommencement.lean --check-downstream`: 2 candidates (2 valid, 0 invalid), 2/2 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

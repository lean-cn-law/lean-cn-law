# Penalties for illegal occupation or damage of farmland infrastructure: Black Soil Protection Law Art. 30

[中文](../../../topics/ecology/black-soil-farmland-infrastructure-penalty.md) · [Lean model](../../../../CnLaw/Semantics/Ecology/BlackSoil/FarmlandInfrastructurePenalty.lean) · [Mapping shard](../../mapping/ecology/black-soil-farmland-infrastructure-penalty.md)

Article 30 provides that illegal occupation or damage of black soil farmland infrastructure triggers orders to stop and restore within a time limit, and a fine between one and three times the restoration cost.

## Source and scope

- PRC Black Soil Protection Law (`cn_07_021`, adopted 2022-06-24, effective 2022-08-01).
- Does not duplicate existing `BlackSoil` modules.
- Not included: specific findings on illegal occupation/damage, orders, restoration and restoration costs.

## Boundary checked by the model

- **Art. 30**: illegal occupation/damage → order stop ∧ restore within time limit ∧ fine between 1× and 3× restoration cost (exact Nat).

## Examples and boundaries

- Restoration cost 100: fines 100, 200 and 300 hold; 99 and 301 negated.
- Restoration cost 50: fines 50 and 150 hold; 200 negated.
- Unestablished condition is treated as not triggered and holds; negated stop order or restoration yields negation.

## Questions for legal review

1. **"Between one and three times"**: calculation base and whether restoration cost itself is included.
2. **Stop order and restoration**: alignment with Administrative Compulsion Law substitute performance and costs.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 30 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Ecology.BlackSoil.FarmlandInfrastructurePenalty`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/FarmlandInfrastructurePenalty.lean --check-downstream`: 19 candidates (19 valid, 0 invalid), 19/19 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

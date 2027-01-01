# Legal liability for violating the Law: Environmental Protection Tax Law Art. 23

[中文](../../../topics/economic/environmental-tax-liability.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxLiability.lean) · [Mapping shard](../../mapping/economic/environmental-tax-liability.md)

Article 23 provides that where taxpayers, tax authorities, ecology and environment departments and their staff violate this Law, legal liability is pursued under the Tax Collection and Administration Law, the Environmental Protection Law and relevant laws and regulations.

## Source and scope

- PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28).
- Does not duplicate existing `EnvironmentalTaxDischarge` and other modules.
- Not included: whether the Law is violated and specific liability.

## Boundary checked by the model

- **Art. 23**: where this Law is violated, legal liability must be pursued according to the listed and relevant laws and regulations.

## Examples and boundaries

- A non-violation is treated as not triggered and holds; a violation without liability is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Violating this Law"**: order of application between the Tax Collection and Administration Law and Environmental Protection Law where liabilities overlap.
2. **Staff liability**: link to public official discipline and criminal law.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 23 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxLiability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxLiability.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

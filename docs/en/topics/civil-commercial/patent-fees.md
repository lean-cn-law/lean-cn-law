# Fee payment for patent applications and other formalities: Patent Law Art. 81

[中文](../../../topics/civil-commercial/patent-fees.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFees.lean) · [Mapping shard](../../mapping/civil-commercial/patent-fees.md)

Article 81 provides that fees are paid according to regulations when applying to the State Council patent administration department for a patent and handling other formalities.

## Source and scope

- PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01).
- Does not duplicate existing `Patent*` modules.
- Not included: specific findings on applications, formalities and fee amounts.

## Boundary checked by the model

- **Art. 81**: where a patent is applied for or other formalities are handled with the State Council patent administration department, fees must be paid according to regulations.

## Examples and boundaries

- No application or formality is treated as not triggered and holds; application/formality with payment holds; non-payment is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"According to regulations"**: fee standards are set by price and finance authorities together with the patent administration department, with specific items determined by regulations.
2. **Consequences of non-payment**: deemed withdrawal, termination or refusal under the Implementing Regulations is checked separately.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 81 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentFees`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentFees.lean --check-downstream`: 6 candidates (6 valid, 0 invalid), 6/6 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

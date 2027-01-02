# Liability for failure to perform duties and for violations: Rural Revitalization Promotion Law Art. 73

[中文](../../../topics/economic/rural-revitalization-liability.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/Liability.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-liability.md)

Article 73 has two paragraphs covering accountability for government and departmental failure to perform duties, and punishment and criminal liability for violations of relevant laws and regulations.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: determination of duty performance, violations, crime constitution, accountability, and punishment.

## Boundary checked by the model

- **Art. 73 para. 1**: where failure or improper performance holds, accountability must be pursued and sanctions imposed on directly responsible persons according to law.
- **Art. 73 para. 2**: where a violation of agricultural product quality safety, ecological environmental protection, land management or other laws holds, competent departments must punish according to law; where violation and crime both hold, criminal liability must be pursued according to law.

## Examples and boundaries

- An unestablished condition is treated as not triggered and holds; an established condition with all consequences holds; an established condition with any failed consequence is negated; undetermined facts propagate under strong Kleene semantics.

## Questions for legal review

1. **"Failure or improper performance" in para. 1**: relation to administrative sanction and public official discipline laws, and identification of directly responsible supervisors.
2. **"Where a crime is constituted" in para. 2**: whether a criminal judgment is a prerequisite or administrative determination suffices.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 73 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.Liability`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/Liability.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

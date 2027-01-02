# Agricultural support system and fiscal investment guarantee: Rural Revitalization Promotion Law Art. 58

[中文](../../../topics/economic/rural-revitalization-fiscal-support.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/FiscalSupport.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-fiscal-support.md)

Article 58 has three paragraphs covering the agricultural support and protection system, fiscal investment guarantees, provincial government bonds, and performance management of agriculture-related funds.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: whether each task is performed and interpretation of concepts such as "according to law" and "budget performance management".

## Boundary checked by the model

- **Art. 58 para. 1**: establish agricultural support and protection system ∧ establish fiscal investment guarantee system ∧ prioritize rural revitalization fiscal investment ∧ continuously increase investment intensity ∧ continuously increase total amount ∧ align with objectives and tasks.
- **Art. 58 para. 2**: provincial government issues government bonds according to law ∧ proceeds used for modern agricultural facilities and rural construction.
- **Art. 58 para. 3**: improve long-term mechanism for coordinating and integrating agriculture-related funds ∧ strengthen fiscal fund supervision ∧ fully implement budget performance management ∧ improve fund-use efficiency.

## Examples and boundaries

- Para. 1 holds where all six tasks hold; negated where any is negated; undetermined where any is undetermined.
- Para. 2 holds where both conditions hold; negated where either is negated; undetermined where either is undetermined.
- Para. 3 holds where all four tasks hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Align with rural revitalization objectives and tasks" in para. 1**: assessment baseline and dynamic adjustment.
2. **"May issue government bonds according to law" in para. 2**: scope of authorization and legal effect of use restrictions.
3. **"Fully implement budget performance management" in para. 3**: whether it includes ex ante evaluation and application of results.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 58 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.FiscalSupport`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/FiscalSupport.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

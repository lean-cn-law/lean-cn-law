# Special funds and rural revitalization funds: Rural Revitalization Promotion Law Art. 62

[中文](../../../topics/economic/rural-revitalization-finance-support.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/FinanceSupport.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-finance-support.md)

Article 62 has three paragraphs covering regulated support from special funds, market-oriented rural revitalization funds, and local improvements to the investment and financing environment.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: whether each requirement is met and interpretation of concepts such as "according to regulations" and "market-oriented manner".

## Boundary checked by the model

- **Art. 62 para. 1**: regulated management and use of special funds ∧ strengthened support for rural revitalization.
- **Art. 62 para. 2**: support for market-oriented establishment of rural revitalization funds ∧ focus on rural industry development and public infrastructure.
- **Art. 62 para. 3**: optimizing rural business environment ∧ encouraging innovative investment and financing methods ∧ guiding social capital to rural areas.

## Examples and boundaries

- Para. 1 holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.
- Para. 2 holds where both requirements hold; negated where either is negated; undetermined where either is undetermined.
- Para. 3 holds where all three requirements hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"According to regulations" in para. 1**: scope of the referenced regulations and identification of relevant special funds.
2. **"Market-oriented manner" in para. 2**: whether direct fiscal establishment is excluded.
3. **"Guide social capital" in para. 3**: whether indirect policy tools are included.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 62 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.FinanceSupport`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/FinanceSupport.lean --check-downstream`: 22 candidates (22 valid, 0 invalid), 22/22 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

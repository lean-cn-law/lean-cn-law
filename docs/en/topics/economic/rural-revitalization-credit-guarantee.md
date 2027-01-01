# Fiscal and financial policies and agricultural credit guarantee: Rural Revitalization Promotion Law Art. 63

[中文](../../../topics/economic/rural-revitalization-credit-guarantee.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/CreditGuarantee.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-credit-guarantee.md)

Article 63 has two paragraphs covering fiscal and financial support policies, the financing guarantee mechanism, and the service targets of agricultural credit guarantee institutions.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: implementation of each task and the meaning of "mainly", "directly related to agricultural production" and "other policy measures".

## Boundary checked by the model

- **Art. 63 para. 1**: comprehensive application of fiscal, financial and other policy measures ∧ improved government financing guarantee mechanism ∧ improved rural asset mortgage capacity according to law ∧ improved financial support and services for rural revitalization ∧ strengthened financial support and services for rural revitalization.
- **Art. 63 para. 2**: mainly serves business entities engaged in agricultural production ∧ mainly serves business entities directly related to agricultural production.

## Examples and boundaries

- Para. 1 holds where all five tasks hold; negated where any is negated; undetermined where any is undetermined.
- Para. 2 holds where both service categories are mainly served; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **"Other policy measures" in para. 1**: whether non-fiscal/financial measures such as land and industrial policies are included.
2. **"Mainly" in para. 2**: whether the threshold is one half or higher.
3. **"Directly related to agricultural production" in para. 2**: whether upstream and downstream entities such as input supply, processing and distribution are included.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 63 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.CreditGuarantee`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/CreditGuarantee.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

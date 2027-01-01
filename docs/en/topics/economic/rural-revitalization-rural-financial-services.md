# Rural financial service system: Rural Revitalization Promotion Law Art. 65

[中文](../../../topics/economic/rural-revitalization-rural-financial-services.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/RuralFinancialServices.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-rural-financial-services.md)

Article 65 has four paragraphs covering the rural financial service system, policy financial institutions, commercial banks, and rural small and medium-sized financial institutions.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: whether each task is performed and interpretation of concepts such as "multi-tier, wide-coverage and sustainable" and "mainly".

## Boundary checked by the model

- **Art. 65 para. 1**: establish a multi-tier, wide-coverage, sustainable rural financial service system ∧ improve assessment and evaluation mechanisms ∧ promote rural inclusive finance ∧ encourage financial institutions to allocate more resources to key areas and weak links according to law.
- **Art. 65 para. 2**: policy financial institution provides credit support and other financial services within business scope ∧ increases support.
- **Art. 65 para. 3**: combines functional positioning and business strengths ∧ innovates products and service models ∧ expands basic financial service coverage ∧ increases credit scale for farmers and agricultural business entities ∧ provides rural revitalization financial services.
- **Art. 65 para. 4**: mainly serves local agriculture, rural areas and farmers ∧ newly added lendable funds mainly used for local agriculture and rural development.

## Examples and boundaries

- Para. 1 holds where all four tasks hold; negated where any is negated; undetermined where any is undetermined.
- Para. 2 holds where both tasks hold; negated where either is negated; undetermined where either is undetermined.
- Para. 3 holds where all five tasks hold; negated where any is negated; undetermined where any is undetermined.
- Para. 4 holds where both tasks hold; negated where either is negated; undetermined where either is undetermined.

## Questions for legal review

1. **"Multi-tier, wide-coverage and sustainable" in para. 1**: whether the three are independent elements of the rural financial service system.
2. **"Within business scope" in para. 2**: whether the scope limitation is a precondition of the obligation.
3. **"Mainly" in para. 4**: ratio thresholds for service recipients and newly added lendable funds.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 65 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.RuralFinancialServices`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/RuralFinancialServices.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

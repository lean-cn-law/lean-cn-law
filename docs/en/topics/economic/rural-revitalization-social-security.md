# Coordinated social security and social assistance: Rural Revitalization Promotion Law Art. 54

[中文](../../../topics/economic/rural-revitalization-social-security.md) · [Lean model](../../../../CnLaw/Semantics/Economic/RuralRevitalization/SocialSecurity.lean) · [Mapping shard](../../mapping/economic/rural-revitalization-social-security.md)

Article 54 has three paragraphs covering coordinated urban-rural social security, support for farmers' insurance enrolment, and social assistance and care services.

## Source and scope

- PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01).
- Does not duplicate existing `RuralRevitalization` modules.
- Not included: whether each task is performed and the meaning of "in accordance with regulations", "eligible" and "social assistance such as ...".

## Boundary checked by the model

- **Art. 54 para. 1**: improved urban-rural social security system ∧ sound safeguard mechanism ∧ support for rural management and service capacity ∧ normal basic pension benefit determination and adjustment mechanism ∧ gradual raising of benefits.
- **Art. 54 para. 2**: support for farmers' urban-rural resident basic pension and medical insurance enrolment ∧ encouragement of eligible flexible-employment and agricultural industrialization workers to join employee social insurance.
- **Art. 54 para. 3**: coordinated urban-rural minimum living guarantee systems ∧ raised rural social assistance for persons in extreme poverty ∧ strengthened care services for specified groups ∧ support for inclusive and mutual-aid elderly care.

## Examples and boundaries

- Para. 1 holds where all five tasks hold; negated where any is negated; undetermined where any is undetermined.
- Para. 2 holds where both tasks hold; negated where either is negated; undetermined where either is undetermined.
- Para. 3 holds where all four tasks hold; negated where any is negated; undetermined where any is undetermined.

## Questions for legal review

1. **"Gradually raise" in para. 1**: whether it is a continuing rather than point-in-time obligation.
2. **"Encourage eligible" in para. 2**: legal effect of the encouraging norm and the criterion for eligibility.
3. **"Social assistance such as ..." and "inclusive and mutual-aid elderly care" in para. 3**: scope and determination.

## Scope and validation

- The model proves the logical consequence of the conditions in Art. 54 for given fact inputs; determining elements and facts is external and does not replace adjudication.
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.SocialSecurity`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 architectural issues for this module.
- The model provides dual iff characterisations (`.established` and `.negated` via `*_negated_iff`), which together exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/SocialSecurity.lean --check-downstream`: 24 candidates (24 valid, 0 invalid), 24/24 killed, 0 survived.
- `#print axioms` for public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.

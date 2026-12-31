# Scope of application and duty of compliance: Metrology Law Art. 2

[中文](../../../topics/economic/metrology-scope-compliance.md) · [Lean model](../../../../CnLaw/Semantics/Economic/Metrology/ApplicationScopeAndCompliance.lean) · [Mapping](../../mapping/economic/metrology-scope-compliance.md)

Article 2 of the Metrology Law provides: 在中华人民共和国境内，建立计量基准器具、计量标准器具，进行计量检定，制造、修理、销售、使用计量器具，必须遵守本法。

## Sources and scope

- The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26).
- Distinct from the existing `Metrology` modules; no duplication.
- Not covered: specific assessment of territory, metrology activities and the duty of compliance.

## Boundaries proved by the model

- **Article 2**: within the territory of the PRC ∧ establishes metrology benchmark instruments ∧ establishes metrology standard instruments ∧ conducts metrology verification ∧ manufactures, repairs, sells or uses measuring instruments ∧ must comply with this Law.

## Examples and boundaries

- Five-way conjunction: any element negated → negated; an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Within the territory”**: application in bonded zones, HK/Macau/Taiwan, etc.
2. **“Metrology verification”**: scope of compulsory verification.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 2 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

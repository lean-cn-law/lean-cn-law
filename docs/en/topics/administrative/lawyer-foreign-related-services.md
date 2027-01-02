# Foreign-related legal services: Law of Lawyers Art. 7

[中文](../../../topics/administrative/lawyer-foreign-related-services.md) · [Lean model](../../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/ForeignRelatedLegalServices.lean) · [Mapping](../../mapping/administrative/lawyer-foreign-related-services.md)

Article 7 of the Law of Lawyers provides: 国家积极发展涉外法律服务业，加强涉外律师人才培养，支持律师事务所提升涉外法律服务能力水平，鼓励律师行业加强国际交流合作，维护当事人的合法权益，服务高质量发展和高水平对外开放。

## Sources and scope

- The Law of Lawyers of the PRC (`cn_04_027`, fourth amendment 2026-08-28, effective 2026-09-01).
- Distinct from the existing `LawyersAndNotarization` modules; no duplication.
- Not covered: specific assessment of measures and objectives.

## Boundaries proved by the model

- **Article 7**: develop foreign-related legal services industry ∧ cultivate foreign-related lawyers ∧ support law firms' capacity ∧ encourage international exchange and cooperation ∧ protect parties' lawful rights and interests ∧ serve high-quality development and high-level opening-up.

## Examples and boundaries

- Six-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Foreign-related lawyers”**: cultivation standards and recognition.
2. **“Foreign-related legal service capacity”**: evaluation indicators.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 7 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.ForeignRelatedLegalServices` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.ForeignRelatedLegalServices.lean --check-downstream` generated 22 candidates (22 valid, 0 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

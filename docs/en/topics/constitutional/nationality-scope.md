# Scope of application: Nationality Law Art. 1

[中文](../../../topics/constitutional/nationality-scope.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityScope.lean) · [Mapping](../../mapping/constitutional/nationality-scope.md)

Article 1 of the Nationality Law provides: 中华人民共和国国籍的取得、丧失和恢复，都适用本法。

## Sources and scope

- The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10).
- Distinct from the existing `Nationality` modules; no duplication.
- Not covered: specific assessment of acquisition, loss and restoration of nationality.

## Boundaries proved by the model

- **Article 1**: acquisition governed by this Law ∧ loss governed by this Law ∧ restoration governed by this Law.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Acquisition, loss and restoration”**: coordination with SAR passport and related rules.
2. **“All governed by this Law”**: whether international treaty exceptions exist.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 1 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityScope` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityScope.lean --check-downstream` generated 9 candidates (9 valid, 0 invalid), killed 9/9 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

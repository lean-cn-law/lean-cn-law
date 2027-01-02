# Conditions for Chinese citizens to renounce PRC nationality: Nationality Law Art. 10

[中文](../../../topics/constitutional/nationality-renunciation-conditions.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityRenunciationConditions.lean) · [Mapping](../../mapping/constitutional/nationality-renunciation-conditions.md)

Article 10 of the Nationality Law provides: 中国公民具有下列条件之一的，可以经申请批准退出中国国籍：一、外国人的近亲属；二、定居在外国的；三、有其它正当理由。

## Sources and scope

- The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10).
- Distinct from the existing `Nationality` modules; no duplication.
- Not covered: specific assessment of Chinese citizen status, conditions and approval.

## Boundaries proved by the model

- **Article 10**: Chinese citizen ∧ one of the three conditions ∧ renunciation approved upon application.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Other legitimate reasons”**: scope of the catch-all.
2. **“Settled abroad”**: criteria for settlement.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 10 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationConditions.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

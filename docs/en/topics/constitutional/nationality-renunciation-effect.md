# Effect of renouncing PRC nationality: Nationality Law Art. 11

[中文](../../../topics/constitutional/nationality-renunciation-effect.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityRenunciationEffect.lean) · [Mapping](../../mapping/constitutional/nationality-renunciation-effect.md)

Article 11 of the Nationality Law provides: 申请退出中国国籍获得批准的，即丧失中国国籍。

## Sources and scope

- The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10).
- Distinct from the existing `Nationality` modules; no duplication.
- Not covered: specific assessment of renunciation approval and immediate loss of nationality.

## Boundaries proved by the model

- **Article 11**: renunciation approved upon application ∧ immediately loses PRC nationality.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Immediately loses”**: effective time and burden of proof.
2. **“Approved”**: remedies for denial.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 11 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationEffect` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityRenunciationEffect.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

# Effects of joining PRC nationality: Nationality Law Art. 8

[中文](../../../topics/constitutional/nationality-naturalization-effects.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityNaturalizationEffects.lean) · [Mapping](../../mapping/constitutional/nationality-naturalization-effects.md)

Article 8 of the Nationality Law provides: 申请加入中国国籍获得批准的，即取得中国国籍；被批准加入中国国籍的，不得再保留外国国籍。

## Sources and scope

- The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10).
- Distinct from the existing `Nationality` modules; no duplication.
- Not covered: specific assessment of acquisition of nationality and non-retention of foreign nationality.

## Boundaries proved by the model

- **Article 8**: approved application acquires PRC nationality ∧ approved naturalized person may not retain foreign nationality.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“May not retain foreign nationality”**: proof of renunciation of foreign nationality and transition.
2. **“Immediately acquires”**: effective time point.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 8 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationEffects` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationEffects.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

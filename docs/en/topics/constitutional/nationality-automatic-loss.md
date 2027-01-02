# Automatic loss of PRC nationality upon voluntary acquisition of foreign nationality: Nationality Law Art. 9

[中文](../../../topics/constitutional/nationality-automatic-loss.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityAutomaticLoss.lean) · [Mapping](../../mapping/constitutional/nationality-automatic-loss.md)

Article 9 of the Nationality Law provides: 定居外国的中国公民，自愿加入或取得外国国籍的，即自动丧失中国国籍。

## Sources and scope

- The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10).
- Distinct from the existing `Nationality` modules; no duplication.
- Not covered: specific assessment of settlement abroad, voluntary acquisition of foreign nationality and automatic loss.

## Boundaries proved by the model

- **Article 9**: Chinese citizen settled abroad ∧ voluntarily joins or acquires foreign nationality ∧ automatically loses PRC nationality.

## Examples and boundaries

- Three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Settled abroad”**: criteria for settlement.
2. **“Voluntarily”**: situations of involuntary acquisition of foreign nationality.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 9 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityAutomaticLoss` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityAutomaticLoss.lean --check-downstream` generated 10 candidates (10 valid, 0 invalid), killed 10/10 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

# Handling only upon complaint: the two-tier split and exception under Criminal Law Art. 98

[中文](../../../topics/criminal/criminal-complaint-only-offenses.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ComplaintOnlyOffensesCrime.lean) · [Mapping](../../mapping/criminal/criminal-complaint-only-offenses.md)

Article 98 of the Criminal Law provides: “handling only upon complaint” as used in this Law means that the case is handled only upon the victim's complaint. If the victim cannot complain because of coercion or intimidation, the people's procuratorate and the victim's close relatives may also complain.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 98.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “victim's complaint”, “coercion or intimidation making complaint impossible” and “the people's procuratorate and the victim's close relatives”; discretion of “may also complain”.

## Boundaries proved by the model

- **Article 98 para. 1 (two-tier split)**: complaint-only offence ∧ victim complains → handled upon complaint; victim does not complain → not handled upon complaint; the tiers are exclusive.
- **Article 98 para. 2 (other complainants)**: victim coerced or intimidated ∧ victim unable to complain → procuratorate and close relatives may also complain.

## Examples and boundaries

- Para. 1: complaint-only offence and victim complains → first tier established, second negated; victim does not complain → second tier established; victim's complaint undetermined → both tiers undetermined.
- Para. 2: both elements established → established; any element negated → negated; with no element negated, an undetermined element → undetermined.

## Questions for legal review

1. **“Victim's complaint”**: form and withdrawal.
2. **“Coercion or intimidation making complaint impossible”**: the assessment standard.
3. **“Close relatives”**: scope.
4. **Discretion of “may also complain”**: standard (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 98 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ComplaintOnlyOffensesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ComplaintOnlyOffensesCrime.lean --check-downstream` generated 19 candidates (19 valid, 0 invalid), killed 19/19 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

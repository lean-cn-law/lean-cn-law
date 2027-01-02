# Tipping off offenders: the four elements and offence referral under Criminal Law Art. 362

[中文](../../../topics/criminal/criminal-tipping-off-offenders.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/TippingOffOffendersCrime.lean) · [Mapping](../../mapping/criminal/criminal-tipping-off-offenders.md)

Article 362 of the Criminal Law provides: personnel of hotels, catering services, cultural and entertainment businesses, taxi services and similar units who, when public security organs investigate prostitution or whoring, tip off offenders, in serious circumstances — convicted and punished under Article 310.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 362.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “personnel of hotels, catering, entertainment, taxi and similar units”, “during public security investigation of prostitution or whoring”, “tipping off” and “serious circumstances”; the elements and penalties of Article 310.

## Boundaries proved by the model

- **Article 362 (tipping off offenders)**: personnel of listed units ∧ during public security investigation ∧ tips off offenders ∧ serious circumstances → convicted and punished under Article 310.

## Examples and boundaries

- Four-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → referral established.

## Questions for legal review

1. **“Personnel of listed units”**: scope of the listed industries.
2. **“Tipping off”**: forms of conduct.
3. **“Serious circumstances”**: the assessment standard.
4. **Interaction with Article 310 (harbouring or shielding)**: left to legal review.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 362 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TippingOffOffendersCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TippingOffOffendersCrime.lean --check-downstream` generated 14 candidates (14 valid, 0 invalid), killed 14/14 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

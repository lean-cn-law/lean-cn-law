# Exemption from criminal punishment: the two requirements under Criminal Law Art. 37

[中文](../../../topics/criminal/criminal-exemption-from-punishment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ExemptionFromPunishmentCrime.lean) · [Mapping](../../mapping/criminal/criminal-exemption-from-punishment.md)

Article 37 of the Criminal Law provides: where the circumstances of a crime are minor and no punishment is needed, the offender may be exempted from criminal punishment; however, depending on the case, the offender may be admonished, ordered to make a statement of repentance, apologise or compensate for losses, or be given administrative punishment or sanction by the competent department.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 37.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “minor circumstances” and “no need for punishment”; discretion (“may”); non-penal measures such as admonition, statement of repentance, apology, compensation, or administrative punishment or sanction.

## Boundaries proved by the model

- **Article 37 (exemption from criminal punishment)**: minor circumstances ∧ no need for punishment → may be exempted from criminal punishment.

## Examples and boundaries

- Two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → established.

## Questions for legal review

1. **“Minor circumstances”**: the assessment standard.
2. **“No need for punishment”**: the assessment standard.
3. **Discretion of “may be exempted”**: the standard (not modeled).
4. **Non-penal measures**: admonition, statement of repentance, etc. (not modeled).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 37 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ExemptionFromPunishmentCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- The model carries both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ExemptionFromPunishmentCrime.lean --check-downstream` generated 6 candidates (6 valid, 0 invalid), killed 6/6 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

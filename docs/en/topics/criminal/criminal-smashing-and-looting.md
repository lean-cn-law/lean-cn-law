# Gathering a crowd to smash and loot: the two offence referrals under Criminal Law Art. 289

[中文](../../../topics/criminal/criminal-smashing-and-looting.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SmashingAndLootingCrime.lean) · [Mapping](../../mapping/criminal/criminal-smashing-and-looting.md)

Article 289 of the Criminal Law provides: gathering a crowd to “smash and loot”, causing disability or death — convicted and punished under Articles 234 and 232. Destroying or seizing public or private property: in addition to ordering restitution, the ringleaders shall be convicted and punished under Article 263.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 289.
- Distinct from the existing modules; no duplication.
- Not covered: the assessment of “gathering a crowd to smash and loot”, “causing disability or death”, “destroying or seizing public or private property” and “ringleader”; the elements and penalties of Articles 234, 232 and 263.

## Boundaries proved by the model

- **Article 289 sentence 1 (injury or death)**: gathers a crowd to smash and loot ∧ causes disability or death → convicted and punished under Articles 234 and 232.
- **Article 289 sentence 2 (destroying or seizing property)**: gathers a crowd to smash and loot ∧ destroys or seizes public or private property ∧ ringleader → punished under Article 263 in addition to restitution.

## Examples and boundaries

- Sentence 1 two-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; both established → referral established.
- Sentence 2 three-way conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → referral established.

## Questions for legal review

1. **“Gathering a crowd to smash and loot”**: forms of conduct.
2. **“Causing disability or death”**: interface with Articles 234 and 232.
3. **“Ringleader”**: the assessment standard.
4. **“In addition to ordering restitution”**: interaction between civil restitution and criminal punishment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 289 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SmashingAndLootingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SmashingAndLootingCrime.lean --check-downstream` generated 16 candidates (16 valid, 0 invalid), killed 16/16 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

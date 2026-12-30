# Revocation of probation: grounds and consequence tiers under Criminal Law Art. 77

[中文](../../../topics/criminal/criminal-probation-revocation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProbationRevocationCrime.lean) · [Mapping](../../mapping/criminal/criminal-probation-revocation.md)

Article 77 of the Criminal Law provides: if an offender on probation commits a new crime or is found to have another crime committed before the judgment that has not been sentenced, during the probation period, probation shall be revoked, sentence shall be imposed for the new or newly discovered crime, and the punishment decided under Article 69. If an offender on probation, during the probation period, violates laws, administrative regulations or the probation supervision rules of the relevant State Council department, or violates an injunction in the court judgment, in serious circumstances, probation shall be revoked and the original sentence executed.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 77.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “during the probation period”, “commits a new crime”, “another crime before judgment is found undisclosed” and “serious circumstances”; the specific rules of Article 69 combined punishment, Article 76 treatment at the expiry of probation, and sentencing discretion.

## Boundaries proved by the model

- **Article 77 para. 1 (grounds)**: commits a new crime during the probation period ∨ another crime before judgment is found undisclosed → grounds for revoking probation established.
- **Article 77 para. 2 (grounds)**: (violates probation supervision rules ∨ violates injunction) ∧ serious circumstances → grounds for revoking probation established.
- **Article 77 consequences**: grounds established and revoked for new crime or undisclosed prior crime → punishment decided under Article 69; grounds established and revoked on other grounds → execute the original sentence; the tiers are exclusive.

## Examples and boundaries

- Para. 1: a new crime or an undisclosed prior crime established → established; both negated → negated; one undetermined with the other negated → undetermined.
- Para. 2: (violates supervision rules or injunction) and serious circumstances must both hold; any element negated → negated.
- Exclusivity: when grounds are established and whether revocation is for a new crime or undisclosed prior crime is undetermined, both tiers are undetermined.

## Questions for legal review

1. **“During the probation period”**: interaction with the Article 73 probation period.
2. **“Another crime before judgment is found undisclosed”**: the assessment standard.
3. **“Serious circumstances”**: the para. 2 standard.
4. **Interaction with the Article 69 combined punishment rules**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 77 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationRevocationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationRevocationCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

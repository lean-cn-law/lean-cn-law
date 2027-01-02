# Revocation of parole: grounds and consequence tiers under Criminal Law Art. 86

[中文](../../../topics/criminal/criminal-parole-revocation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ParoleRevocationCrime.lean) · [Mapping](../../mapping/criminal/criminal-parole-revocation.md)

Article 86 of the Criminal Law provides: if an offender on parole commits a new crime during the parole period, parole shall be revoked and combined punishment imposed under Article 71. If, during the parole period, another crime committed before the judgment by the offender on parole is found undisclosed, parole shall be revoked and combined punishment imposed under Article 70. If an offender on parole, during the parole period, violates laws, administrative regulations or the parole supervision rules of the relevant State Council department, without constituting a new crime, parole shall be revoked in accordance with statutory procedure and the offender returned to prison to serve the unserved sentence.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 86.
- Distinct from the existing general-part modules; no duplication.
- Not covered: the assessment of “during the parole period”, “commits a new crime”, “another crime before judgment is found undisclosed”, “violates parole supervision rules” and “does not constitute a new crime”; the specific rules of Articles 70 and 71 combined punishment, Article 85 treatment at the expiry of parole, and sentence calculation.

## Boundaries proved by the model

- **Article 86 paras. 1–2 (grounds)**: commits a new crime during the parole period ∨ another crime before judgment is found undisclosed → grounds for revoking parole established.
- **Article 86 para. 3 (grounds)**: violates parole supervision rules ∧ does not constitute a new crime → grounds for revoking parole in accordance with statutory procedure established.
- **Article 86 consequences**: grounds established and revoked for new crime or undisclosed prior crime → combined punishment under Article 71 or 70; grounds established and revoked on other grounds → returned to prison to serve the unserved sentence; the tiers are exclusive.

## Examples and boundaries

- Paras. 1–2: a new crime or an undisclosed prior crime established → established; both negated → negated; one undetermined with the other negated → undetermined.
- Para. 3: violating supervision rules and not constituting a new crime must both hold; any element negated → negated.
- Exclusivity: when grounds are established and whether revocation is for a new crime or undisclosed prior crime is undetermined, both tiers are undetermined.

## Questions for legal review

1. **“During the parole period”**: interaction with the Article 83 parole period.
2. **“Another crime before judgment is found undisclosed”**: the assessment standard.
3. **“Violates parole supervision rules”**: scope.
4. **Interaction with the Articles 70 and 71 combined punishment rules**: not modeled.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 86 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ParoleRevocationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ParoleRevocationCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

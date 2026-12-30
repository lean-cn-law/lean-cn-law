## Criminal Law Art. 77: revocation of probation

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 77: paragraph 1 — if an offender on probation commits a new crime or is found to have another crime committed before the judgment that has not been sentenced, during the probation period, probation shall be revoked, sentence shall be imposed for the new or newly discovered crime, and the punishment decided under Article 69. Paragraph 2 — if an offender on probation, during the probation period, violates laws, administrative regulations or the probation supervision rules of the relevant State Council department, or violates an injunction in the court judgment, in serious circumstances, probation shall be revoked and the original sentence executed.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ProbationRevocationCrime` · namespace `CnLaw.Semantics.CriminalProbationRevocation`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 77 para. 1 (grounds) | Commits a new crime during the probation period ∨ another crime before judgment is found undisclosed → grounds for revoking probation established. | `art77_new_crime_grounds_iff`, `art77_new_crime_grounds_negated_iff`, `art77_new_crime_grounds_edges` |
| Article 77 para. 2 (grounds) | (Violates probation supervision rules ∨ violates injunction) ∧ serious circumstances → grounds for revoking probation established. | `art77_violation_grounds_iff`, `art77_violation_grounds_negated_iff`, `art77_violation_grounds_edges` |
| Article 77 consequences | Grounds established ∧ revoked for new crime or undisclosed prior crime → sentence for the new or newly discovered crime and decide punishment under Article 69; grounds established ∧ revoked on other grounds → execute the original sentence; the tiers are exclusive. | `art77_consequence_tiers_iff`, `art77_consequence_tiers_negated_iff`, `art77_consequence_tiers_exclusive`, `art77_consequence_tiers_edges` |

**Outside this module.** The assessment of “during the probation period”, “commits a new crime”, “another crime before judgment is found undisclosed” and “serious circumstances”; the specific rules of Article 69 combined punishment, Article 76 treatment at the expiry of probation, and sentencing discretion — all determined by external norms or facts.

**Scope note.** Paragraph 1 grounds are “new crime ∨ undisclosed prior crime”; paragraph 2 grounds are “(violates supervision rules ∨ violates injunction) ∧ serious circumstances”; the consequences have two exclusive tiers (combined punishment and execution of the original sentence). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationRevocationCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationRevocationCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第077条.md`; national coverage entries are in [`data/semantic_coverage/criminal-probation-revocation.json`](../../../../data/semantic_coverage/criminal-probation-revocation.json).

## Criminal Law Art. 14: intentional crime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 14: knowingly committing an act that will cause harmful social consequences and hoping for or allowing such consequences to occur, thereby constituting a crime, is an intentional crime. An intentional crime shall bear criminal responsibility.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.IntentionalCrime` · namespace `CnLaw.Semantics.CriminalIntentionalCrime`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 14 para. 1 (definition) | Knows the act will cause harmful social consequence ∧ hopes for or allows the consequence ∧ thus constitutes a crime → intentional crime. | `art14_intentional_crime_definition_iff`, `art14_intentional_crime_definition_negated_iff`, `art14_intentional_crime_definition_edges` |
| Article 14 para. 2 (liability) | Intentional crime → shall bear criminal responsibility. | `art14_intentional_crime_liability_iff`, `art14_intentional_crime_liability_negated_iff`, `art14_intentional_crime_liability_edges` |

**Outside this module.** The assessment of “knowingly”, “hopes for or allows”, “harmful social consequence” and “thus constitutes a crime”; the definition of crime in Article 13 and the elements of specific offences — all determined by external norms or facts.

**Scope note.** The para. 1 definition is a three-way conjunction; para. 2 is a single-condition rule. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IntentionalCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.IntentionalCrime.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第014条.md`; national coverage entries are in [`data/semantic_coverage/criminal-intentional-crime.json`](../../../../data/semantic_coverage/criminal-intentional-crime.json).

## Criminal Law Art. 13: definition of crime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 13: all acts that endanger national sovereignty, territorial integrity and security; split the State, subvert the people's democratic dictatorship or overthrow the socialist system; disrupt social or economic order; infringe on State-owned or collectively-owned property; infringe on citizens' private property; infringe on citizens' personal rights, democratic rights or other rights; or other acts harmful to society, which are punishable by criminal penalty according to law, are crimes; however, where the circumstances are significantly minor and the harm is insignificant, they are not deemed crimes.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DefinitionOfCrime` · namespace `CnLaw.Semantics.CriminalDefinitionOfCrime`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 13 (seven categories of harmful acts) | Any one of the seven listed categories → harmful social act; all seven negated → none. | `art13_harmful_act_definition_iff`, `art13_harmful_act_definition_negated_iff`, `art13_harmful_act_definition_edges` |
| Article 13 (definition of crime) | Harmful social act ∧ punishable by law ∧ not “circumstances significantly minor and harm insignificant” → crime. | `art13_crime_definition_iff`, `art13_crime_definition_negated_iff`, `art13_crime_definition_edges` |
| Article 13 proviso (not deemed a crime) | Circumstances significantly minor ∧ harm insignificant → not deemed a crime. | `art13_but_book_iff`, `art13_but_book_negated_iff`, `art13_but_book_edges` |

**Outside this module.** The assessment of “circumstances significantly minor”, “harm insignificant” and “punishable by criminal penalty according to law”; the elements of specific offences and Articles 14, 15, 16 — all determined by external norms or facts.

**Scope note.** The seven categories of harmful acts are a disjunction; the definition of crime is the three-way conjunction “harmful act ∧ punishable by law ∧ proviso not satisfied”; the proviso is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DefinitionOfCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.DefinitionOfCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第013条.md`; national coverage entries are in [`data/semantic_coverage/criminal-definition-of-crime.json`](../../../../data/semantic_coverage/criminal-definition-of-crime.json).

## Criminal Law Art. 2: tasks of the criminal law (declaratory provision)

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 2: the tasks of the criminal law of the PRC are to fight all criminal acts with punishment, in order to safeguard national security, safeguard the people's democratic dictatorship and the socialist system, protect State-owned property and property collectively owned by the working people, protect citizens' privately owned property, protect citizens' personal rights, democratic rights and other rights, maintain social and economic order, and safeguard the smooth progress of socialist construction.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.CriminalLawTasksCrime` · namespace `CnLaw.Semantics.CriminalLawTasks`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 2 (tasks of the criminal law, declaratory) | Fight all crimes with punishment ∧ safeguard national security ∧ safeguard the people's democratic dictatorship and socialist system ∧ protect State and collective property ∧ protect citizens' private property ∧ protect citizens' personal, democratic and other rights ∧ maintain social and economic order ∧ safeguard socialist construction → Article 2 tasks requirement satisfied. | `art2_criminal_law_tasks_iff`, `art2_criminal_law_tasks_negated_iff`, `art2_criminal_law_tasks_edges` |

**Outside this module.** This module is an itemized check of a declaratory provision and produces no conviction or sentencing consequence; the interpretive assessment of the tasks, Article 1 (legislative purpose), Articles 3–5 (basic principles) and specific provisions — all determined by external norms or facts.

**Scope note.** Article 2 is a declaratory tasks provision; the model only checks the conjunction of its eight tasks. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CriminalLawTasksCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.CriminalLawTasksCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第002条.md`; national coverage entries are in [`data/semantic_coverage/criminal-law-tasks.json`](../../../../data/semantic_coverage/criminal-law-tasks.json).

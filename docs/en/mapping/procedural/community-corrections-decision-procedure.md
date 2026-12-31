## Community Corrections Law Art. 19: conditions, procedure, education and notification

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 19: when sentencing to public surveillance, pronouncing a suspended sentence, ordering parole, or deciding or approving temporary execution outside prison, the community correction decision authority shall proceed according to the conditions and procedures provided by the Criminal Law, the Criminal Procedure Law and other laws. The authority shall educate the community correction subject, inform them of the rules to be observed during community correction and the legal consequences of violations, and order them to report on time.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.DecisionProcedure`, namespace `CnLaw.Semantics.CommunityCorrections.DecisionProcedure`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 19 para. 1 (conditions and procedure) | (Public surveillance ∨ suspended sentence ∨ parole ∨ temporary execution decision/approval) ∧ follows conditions and procedure in Criminal Law and Criminal Procedure Law → para. 1 satisfied. | `art19_decision_procedure_iff`, `art19_decision_procedure_negated_iff`, `art19_decision_procedure_edges` |
| Article 19 para. 2 (education, notification, reporting) | Educates subject ∧ informs rules and consequences of violation ∧ orders timely reporting → para. 2 satisfied. | `art19_education_notification_iff`, `art19_education_notification_negated_iff`, `art19_education_notification_edges` |

**Outside this module.** The assessment of “conditions and procedures in the Criminal Law, Criminal Procedure Law and other laws”, “rules to be observed during community correction”, “legal consequences of violations” and “report on time” — all determined by external norms or facts.

**Scope note.** Para. 1 of Article 19 is a conjunction of a four-way disjunction and a procedure requirement; para. 2 is a three-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.DecisionProcedure`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.DecisionProcedure.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第019条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-decision-procedure.json`](../../../../data/semantic_coverage/community-corrections-decision-procedure.json).

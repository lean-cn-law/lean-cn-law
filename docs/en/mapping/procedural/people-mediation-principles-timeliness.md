## People's Mediation Law Art. 21: Mediation Principles and Timely On-Site Mediation

Article 21 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) requires mediators to adhere to principles, explain law and reasoning, uphold fairness, and conduct mediation timely and on-site to prevent escalation of conflicts.

Module `CnLaw.Semantics.Procedural.PeopleMediation.MediationPrinciplesAndTimeliness`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.MediationPrinciplesAndTimeliness`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 21(1) (principles) | Adhere to principles ∧ explain law/reasoning ∧ uphold fairness → paragraph 1 holds. | `art21_principles_iff`, `art21_principles_negated_iff`, `art21_principles_edges` |
| Art. 21(2) (timeliness) | Timely ∧ on-site ∧ prevent escalation → paragraph 2 holds. | `art21_timeliness_iff`, `art21_timeliness_negated_iff`, `art21_timeliness_edges` |

**Not included.** Specific findings on principles, law/reasoning, fairness, timeliness/on-site and prevention of escalation are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.MediationPrinciplesAndTimeliness`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/MediationPrinciplesAndTimeliness.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; 20/20 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第021条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-principles-timeliness.json`](../../../../data/semantic_coverage/people-mediation-principles-timeliness.json).

## Community Corrections Law Art. 31: stopping ongoing violations and notifying public security

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 31: when a community correction institution discovers a subject is committing a violation of supervision and management rules or a court prohibition order, it shall stop it immediately; if stopping is ineffective, it shall immediately notify the public security organ to come and handle it.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.StopAndNotify`, namespace `CnLaw.Semantics.CommunityCorrections.StopAndNotify`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 31 sentence 1 (immediate stop) | Discovers ongoing violation of supervision rules or court prohibition order ∧ immediately stops → sentence satisfied. | `art31_stop_violation_iff`, `art31_stop_violation_negated_iff`, `art31_stop_violation_edges` |
| Article 31 sentence 2 (notify public security) | Stop ineffective ∧ immediately notifies public security organ to handle → sentence satisfied. | `art31_notify_police_iff`, `art31_notify_police_negated_iff`, `art31_notify_police_edges` |

**Outside this module.** The assessment of “violation of supervision and management rules”, “violation of court prohibition order”, “immediate stop”, “ineffective stop” and “come and handle” — all determined by external norms or facts.

**Scope note.** Both sentences of Article 31 are two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StopAndNotify`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StopAndNotify.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第031条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-stop-and-notify.json`](../../../../data/semantic_coverage/community-corrections-stop-and-notify.json).

## Community Corrections Law Art. 51: death report and notification

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 51: if a subject dies during community correction, their guardian and family members shall promptly report to the community correction institution. The institution shall promptly notify the community correction decision authority, the local people's procuratorate and the public security organ.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.DeathReport`, namespace `CnLaw.Semantics.CommunityCorrections.DeathReport`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 51 sentence 1 (death report) | Dies during community correction ∧ guardian/family timely reports → sentence 1 satisfied. | `art51_death_report_iff`, `art51_death_report_negated_iff`, `art51_death_report_edges` |
| Article 51 sentence 2 (notification) | Dies during community correction ∧ institution timely notifies authorities → sentence 2 satisfied. | `art51_death_notification_iff`, `art51_death_notification_negated_iff`, `art51_death_notification_edges` |

**Outside this module.** The assessment of “death during community correction”, “promptly” and “decision authority, local procuratorate and public security organ” — all determined by external norms or facts.

**Scope note.** Both sentences of Article 51 are two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.DeathReport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.DeathReport.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第051条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-death-report.json`](../../../../data/semantic_coverage/community-corrections-death-report.json).

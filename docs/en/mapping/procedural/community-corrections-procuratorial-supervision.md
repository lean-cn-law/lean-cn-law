## Community Corrections Law Art. 62: procuratorial corrective opinions, suggestions and written reply

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 62: if the people's procuratorate finds community correction work violates the law, it shall propose corrective opinions and procuratorial suggestions according to law. The relevant unit shall reply in writing on the adoption of such opinions and suggestions, and explain reasons if not adopted.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.ProcuratorialSupervision`, namespace `CnLaw.Semantics.CommunityCorrections.ProcuratorialSupervision`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 62 sentence 1 (procuratorial supervision) | Procuratorate finds work violates law ∧ proposes corrective opinions/suggestions → sentence satisfied. | `art62_procuratorate_supervision_iff`, `art62_procuratorate_supervision_negated_iff`, `art62_procuratorate_supervision_edges` |
| Article 62 sentence 2 (written reply) | Relevant unit receives opinions/suggestions ∧ replies in writing on adoption ∧ explains reasons if not adopted → sentence satisfied. | `art62_written_reply_iff`, `art62_written_reply_negated_iff`, `art62_written_reply_edges` |

**Outside this module.** The assessment of “violation of law”, “corrective opinions/suggestions”, “adoption”, “written reply” and “reasons” — all determined by external norms or facts.

**Scope note.** Sentence 1 of Article 62 is a two-way conjunction; sentence 2 is a three-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ProcuratorialSupervision`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ProcuratorialSupervision.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第062条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-procuratorial-supervision.json`](../../../../data/semantic_coverage/community-corrections-procuratorial-supervision.json).

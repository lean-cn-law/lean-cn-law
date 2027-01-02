## Community Corrections Law Art. 11: organizing social workers

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 11: community correction institutions may, as needed, organize social workers with professional knowledge or practical experience in law, education, psychology, social work, etc., to carry out community correction-related work.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.SocialWorkers`, namespace `CnLaw.Semantics.CommunityCorrections.SocialWorkers`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 11 (organizing social workers) | As needed ∧ qualified social worker ∧ organizes to carry out community correction work → Article 11 satisfied. | `art11_social_workers_iff`, `art11_social_workers_negated_iff`, `art11_social_workers_edges` |

**Outside this module.** The assessment of “as needed”, “social workers with professional knowledge or practical experience in law, education, psychology, social work, etc.” and “community correction-related work” — all determined by external norms or facts.

**Scope note.** Article 11 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SocialWorkers`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SocialWorkers.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第011条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-social-workers.json`](../../../../data/semantic_coverage/community-corrections-social-workers.json).

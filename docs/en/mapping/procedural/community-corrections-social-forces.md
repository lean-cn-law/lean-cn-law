## Community Corrections Law Art. 13: encouraging and supporting social forces

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 13: the State encourages and supports enterprises, public institutions, social organizations, volunteers and other social forces to participate in community correction work according to law.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.SocialForces`, namespace `CnLaw.Semantics.CommunityCorrections.SocialForces`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 13 (encouraging social forces) | State encourages and supports ∧ enterprise/public institution/social organization/volunteer ∧ participates according to law → Article 13 satisfied. | `art13_social_forces_participation_iff`, `art13_social_forces_participation_negated_iff`, `art13_social_forces_participation_edges` |

**Outside this module.** The assessment of “enterprises, public institutions, social organizations, volunteers and other social forces” and “participating in community correction according to law” — all determined by external norms or facts.

**Scope note.** Article 13 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SocialForces`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SocialForces.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第013条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-social-forces.json`](../../../../data/semantic_coverage/community-corrections-social-forces.json).

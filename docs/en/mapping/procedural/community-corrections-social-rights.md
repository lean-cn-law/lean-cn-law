## Community Corrections Law Art. 43: social assistance, social insurance, legal aid and assistance duty

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 43: subjects may, according to relevant State regulations, apply for social assistance, participate in social insurance and obtain legal aid; community correction institutions shall give necessary assistance.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.SocialRights`, namespace `CnLaw.Semantics.CommunityCorrections.SocialRights`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 43 (rights matters) | According to State regulations ∧ applies for social assistance ∧ participates in social insurance ∧ obtains legal aid → rights bundle satisfied. | `art43_social_rights_iff`, `art43_social_rights_negated_iff`, `art43_social_rights_edges` |
| Article 43 (institution assistance) | Subject exercises these rights ∧ institution gives necessary assistance → assistance duty satisfied. | `art43_institution_assistance_iff`, `art43_institution_assistance_negated_iff`, `art43_institution_assistance_edges` |

**Outside this module.** The assessment of “relevant State regulations”, “social assistance”, “social insurance”, “legal aid” and “necessary assistance” — all determined by external norms or facts.

**Scope note.** The rights bundle of Article 43 is a four-way conjunction; institution assistance is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SocialRights`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SocialRights.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第043条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-social-rights.json`](../../../../data/semantic_coverage/community-corrections-social-rights.json).

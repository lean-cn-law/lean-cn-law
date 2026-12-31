## Community Corrections Law Art. 42: organizing participation in public welfare activities

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 42: community correction institutions may, based on a subject's personal strengths, organize them to participate in public welfare activities to repair social relations and cultivate social responsibility.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.PublicWelfare`, namespace `CnLaw.Semantics.CommunityCorrections.PublicWelfare`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 42 (public welfare activities) | Based on personal strengths ∧ organizes participation in public welfare activities ∧ repairs social relations ∧ cultivates social responsibility → Article 42 satisfied. | `art42_public_welfare_iff`, `art42_public_welfare_negated_iff`, `art42_public_welfare_edges` |

**Outside this module.** The assessment of “personal strengths”, “public welfare activities”, “repair social relations” and “cultivate social responsibility” — all determined by external norms or facts.

**Scope note.** Article 42 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.PublicWelfare`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.PublicWelfare.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第042条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-public-welfare.json`](../../../../data/semantic_coverage/community-corrections-public-welfare.json).

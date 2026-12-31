## Community Corrections Law Art. 35: venues and conditions for education and assistance, and people's organizations

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 35: local governments at or above county level and their departments shall, through various forms, provide necessary venues and conditions for education and assistance of subjects and mobilize social forces to participate. Relevant people's organizations shall assist community correction institutions in education and assistance work according to law.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.EducationSupport`, namespace `CnLaw.Semantics.CommunityCorrections.EducationSupport`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 35 para. 1 (government support) | Local government at/above county level and departments ∧ provides venues/conditions through various forms ∧ mobilizes social forces → para. 1 satisfied. | `art35_government_support_iff`, `art35_government_support_negated_iff`, `art35_government_support_edges` |
| Article 35 para. 2 (people's organizations) | Relevant people's organization ∧ assists institution according to law ∧ does education/assistance work → para. 2 satisfied. | `art35_people_organizations_assistance_iff`, `art35_people_organizations_assistance_negated_iff`, `art35_people_organizations_assistance_edges` |

**Outside this module.** The assessment of “local governments at/above county level”, “various forms”, “necessary venues and conditions”, “social forces” and “relevant people's organizations” — all determined by external norms or facts.

**Scope note.** Both paragraphs of Article 35 are three-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EducationSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EducationSupport.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第035条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-education-support.json`](../../../../data/semantic_coverage/community-corrections-education-support.json).

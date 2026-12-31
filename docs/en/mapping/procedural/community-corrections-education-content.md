## Community Corrections Law Art. 36: legal and moral education and individualized instruction

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 36: as needed, community correction institutions shall provide legal and moral education to subjects, enhance their rule-of-law concept, and improve their moral quality and remorse. Education shall be based on the subject's individual characteristics, daily performance and other actual circumstances, fully consider their work and life situation, and be individualized.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.EducationContent`, namespace `CnLaw.Semantics.CommunityCorrections.EducationContent`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 36 para. 1 (content and objectives) | As needed ∧ conducts legal/moral education ∧ enhances rule-of-law concept ∧ improves moral quality and remorse → para. 1 satisfied. | `art36_education_content_iff`, `art36_education_content_negated_iff`, `art36_education_content_edges` |
| Article 36 para. 2 (individualized education) | Based on individual characteristics and performance ∧ fully considers work and life ∧ teaches according to aptitude → para. 2 satisfied. | `art36_individualized_education_iff`, `art36_individualized_education_negated_iff`, `art36_individualized_education_edges` |

**Outside this module.** The assessment of “as needed”, “legal and moral education”, “rule-of-law concept”, “moral quality and remorse”, “individual characteristics and daily performance”, “individualized instruction” — all determined by external norms or facts.

**Scope note.** Para. 1 of Article 36 is a four-way conjunction; para. 2 is a three-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EducationContent`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EducationContent.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第036条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-education-content.json`](../../../../data/semantic_coverage/community-corrections-education-content.json).

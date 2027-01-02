## Community Corrections Law Art. 2: subjects of community correction and scope of this Law

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 2: community correction shall be carried out according to law for offenders sentenced to public surveillance, suspended sentences, parole or temporary execution outside prison. This Law applies to supervision, education and assistance activities for community correction subjects.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.ScopeOfApplication`, namespace `CnLaw.Semantics.CommunityCorrections.ScopeOfApplication`. Distinct from the existing `CommunityCorrections/Execution` and `RevocationReview` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 2 para. 1 (four categories of community correction subjects) | Sentenced to public surveillance ∨ suspension ∨ parole ∨ temporary execution outside prison → community correction according to law. | `art2_community_correction_applicability_iff`, `art2_community_correction_applicability_negated_iff`, `art2_community_correction_applicability_edges` |
| Article 2 para. 2 (scope of this Law) | Community correction subject ∧ supervision, education or assistance activities → this Law applies. | `art2_scope_of_law_iff`, `art2_scope_of_law_negated_iff`, `art2_scope_of_law_edges` |

**Outside this module.** The assessment and implementation of “offenders sentenced to public surveillance, suspended sentences, parole or temporary execution outside prison”, “community correction subjects” and “supervision, education or assistance activities” — all determined by external norms or facts.

**Scope note.** The four categories in para. 1 are alternatives (disjunction); para. 2 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ScopeOfApplication`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ScopeOfApplication.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第002条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-scope-of-application.json`](../../../../data/semantic_coverage/community-corrections-scope-of-application.json).

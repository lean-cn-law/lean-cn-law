## Community Corrections Law Art. 4: obligations of subjects and protection of rights

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 4: community correction subjects shall accept community correction according to law and obey supervision and management. Community correction work shall be conducted according to law, respecting and protecting human rights. The personal rights, property rights and other rights enjoyed by community correction subjects according to law shall not be infringed, and they shall not be discriminated against in employment, education or social security.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.RightsAndObligations`, namespace `CnLaw.Semantics.CommunityCorrections.RightsAndObligations`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 4 para. 1 (obligations of subjects) | Accepts community correction according to law ∧ obeys supervision → obligation satisfied. | `art4_object_obligations_iff`, `art4_object_obligations_negated_iff`, `art4_object_obligations_edges` |
| Article 4 para. 2 sentence 1 (lawful conduct, human rights) | Work conducted according to law ∧ respects and protects human rights → requirement satisfied. | `art4_work_requirements_iff`, `art4_work_requirements_negated_iff`, `art4_work_requirements_edges` |
| Article 4 para. 2 sentence 2 (non-discrimination) | Subject ∧ in employment, education or social security ∧ not discriminated → non-discrimination satisfied. | `art4_non_discrimination_iff`, `art4_non_discrimination_negated_iff`, `art4_non_discrimination_edges` |

**Outside this module.** The assessment of “community correction subject”, “accepting community correction according to law”, “obeying supervision”, “conducted according to law”, “respecting and protecting human rights” and “discrimination”, and the declaratory principle that personal, property and other rights are not infringed — all determined by external norms or facts.

**Scope note.** Para. 1, para. 2 sentence 1 and para. 2 sentence 2 are two-way, two-way and three-way conjunctions respectively (with “not discriminated” as a negative element). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.RightsAndObligations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.RightsAndObligations.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第004条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-rights-and-obligations.json`](../../../../data/semantic_coverage/community-corrections-rights-and-obligations.json).

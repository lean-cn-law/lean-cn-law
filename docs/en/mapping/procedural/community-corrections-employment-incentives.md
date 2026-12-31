## Community Corrections Law Art. 41: jobs, vocational training and preferential policies

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 41: the State encourages enterprises, public institutions and social organizations to provide jobs and vocational skills training for subjects. Enterprises recruiting eligible subjects enjoy State preferential policies according to rules.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentIncentives`, namespace `CnLaw.Semantics.CommunityCorrections.EmploymentIncentives`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 41 sentence 1 (encouraging jobs and training) | State encourages enterprise/public institution/social organization ∧ provides jobs and vocational training → sentence satisfied. | `art41_employment_encouragement_iff`, `art41_employment_encouragement_negated_iff`, `art41_employment_encouragement_edges` |
| Article 41 sentence 2 (preferential policy) | Enterprise recruits eligible subject ∧ enjoys State preferential policy under rules → sentence satisfied. | `art41_preferential_policy_iff`, `art41_preferential_policy_negated_iff`, `art41_preferential_policy_edges` |

**Outside this module.** The assessment of “enterprises, public institutions and social organizations”, “jobs and vocational training”, “eligible subjects”, “according to rules” and “State preferential policies” — all determined by external norms or facts.

**Scope note.** Both groups of rules in Article 41 are two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentIncentives`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EmploymentIncentives.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第041条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-employment-incentives.json`](../../../../data/semantic_coverage/community-corrections-employment-incentives.json).

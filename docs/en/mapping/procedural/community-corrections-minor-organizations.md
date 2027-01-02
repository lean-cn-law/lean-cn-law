## Community Corrections Law Art. 56: assistance by mass organizations and participation by other social organizations

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 56: the Communist Youth League, women's federations and minors' protection organizations shall assist community correction institutions in minor community correction work according to law. The State encourages other minor-related social organizations to participate and provides policy support according to law.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.MinorOrganizations`, namespace `CnLaw.Semantics.CommunityCorrections.MinorOrganizations`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 56 para. 1 (youth league, women's federation, minors' protection orgs) | Listed organizations ∧ assists institution according to law ∧ does minor community correction work → para. 1 satisfied. | `art56_organizations_assistance_iff`, `art56_organizations_assistance_negated_iff`, `art56_organizations_assistance_edges` |
| Article 56 para. 2 (social organizations) | State encourages minor-related social organizations ∧ participates in work ∧ gives policy support according to law → para. 2 satisfied. | `art56_social_organizations_participation_iff`, `art56_social_organizations_participation_negated_iff`, `art56_social_organizations_participation_edges` |

**Outside this module.** The assessment of the listed organizations, “minor-related social organizations” and “policy support” — all determined by external norms or facts.

**Scope note.** Both paragraphs of Article 56 are three-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorOrganizations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorOrganizations.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第056条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-minor-organizations.json`](../../../../data/semantic_coverage/community-corrections-minor-organizations.json).

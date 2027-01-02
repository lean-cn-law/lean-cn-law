## Community Corrections Law Art. 18: investigation and assessment, and assistance obligation

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 18: the community correction decision authority may, as needed, entrust a community correction institution or relevant social organization to investigate and assess the social danger of the defendant or offender and the impact on the community where they live, submit opinions for reference in deciding community correction. Residents' committees, villagers' committees and other organizations shall provide necessary assistance.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.InvestigationAssessment`, namespace `CnLaw.Semantics.CommunityCorrections.InvestigationAssessment`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 18 sentence 1 (entrusted investigation) | As needed ∧ entrusts a community correction institution or social organization ∧ investigates social danger and community impact → requirement satisfied. | `art18_investigation_assessment_iff`, `art18_investigation_assessment_negated_iff`, `art18_investigation_assessment_edges` |
| Article 18 sentence 2 (assistance obligation) | Residents' committee, villagers' committee or other organization → shall provide necessary assistance. | `art18_assistance_obligation_iff`, `art18_assistance_obligation_negated_iff`, `art18_assistance_obligation_edges` |

**Outside this module.** The assessment and implementation of “community correction decision authority”, “community correction institution or relevant social organization”, “social danger and impact on the community” and “necessary assistance” — all determined by external norms or facts.

**Scope note.** Sentence 1 of Article 18 is a three-way conjunction; sentence 2 is a single-condition applicability rule. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InvestigationAssessment`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InvestigationAssessment.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第018条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-investigation-assessment.json`](../../../../data/semantic_coverage/community-corrections-investigation-assessment.json).

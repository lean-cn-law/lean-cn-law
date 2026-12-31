## Community Corrections Law Art. 25: correction groups, composition and female member requirement

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 25: community correction institutions shall, based on the subject's circumstances, determine a correction group for the subject to implement the corresponding correction plan. As needed, a correction group may be composed of personnel from judicial offices, residents' committees, villagers' committees, the subject's guardians, family members, employer or school, as well as social workers and volunteers. If the subject is female, the correction group shall include female members.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionGroup`, namespace `CnLaw.Semantics.CommunityCorrections.CorrectionGroup`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 25 para. 1 (determining correction group) | Based on subject circumstances ∧ determines group ∧ group implements plan → para. 1 satisfied. | `art25_correction_group_iff`, `art25_correction_group_negated_iff`, `art25_correction_group_edges` |
| Article 25 para. 2 sentence 1 (composition eligibility) | As needed ∧ eligible member category → composition eligibility satisfied. | `art25_group_composition_iff`, `art25_group_composition_negated_iff`, `art25_group_composition_edges` |
| Article 25 para. 2 sentence 2 (female member) | Subject is female ∧ group has female member → sentence satisfied. | `art25_female_member_requirement_iff`, `art25_female_member_requirement_negated_iff`, `art25_female_member_requirement_edges` |

**Outside this module.** The assessment of “subject's circumstances”, “correction group”, “as needed”, “composition categories” and “female members” — all determined by external norms or facts.

**Scope note.** The three groups of rules in Article 25 are conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionGroup`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CorrectionGroup.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第025条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-correction-group.json`](../../../../data/semantic_coverage/community-corrections-correction-group.json).

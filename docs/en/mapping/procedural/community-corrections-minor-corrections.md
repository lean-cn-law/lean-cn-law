## Community Corrections Law Art. 52: targeted correction measures for minor subjects

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 52: based on the minor subject's age, psychological characteristics, developmental needs, growth history, causes of crime, family guardianship and education conditions, institutions shall adopt targeted correction measures. A correction group for a minor shall include persons familiar with the physical and mental characteristics of minors. Community correction for minors shall be conducted separately from that for adults.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.MinorCorrections`, namespace `CnLaw.Semantics.CommunityCorrections.MinorCorrections`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 52 para. 1 (targeted measures) | Based on minor's circumstances ∧ adopts targeted measures → para. 1 satisfied. | `art52_targeted_measures_iff`, `art52_targeted_measures_negated_iff`, `art52_targeted_measures_edges` |
| Article 52 para. 2 (correction group) | Determines group for minor ∧ includes persons familiar with minor characteristics → para. 2 satisfied. | `art52_correction_group_members_iff`, `art52_correction_group_members_negated_iff`, `art52_correction_group_members_edges` |
| Article 52 para. 3 (separate conduct) | Community correction for minor ∧ conducted separately from adults → para. 3 satisfied. | `art52_separate_conduct_iff`, `art52_separate_conduct_negated_iff`, `art52_separate_conduct_edges` |

**Outside this module.** The assessment of “minor subject”, “circumstances”, “targeted measures”, “persons familiar with minor characteristics” and “separate conduct” — all determined by external norms or facts.

**Scope note.** All three paragraphs of Article 52 are two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorCorrections`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorCorrections.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第052条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-minor-corrections.json`](../../../../data/semantic_coverage/community-corrections-minor-corrections.json).

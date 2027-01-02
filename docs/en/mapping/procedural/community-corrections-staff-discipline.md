## Community Corrections Law Art. 14: discipline requirements for staff

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 14: staff of community correction institutions shall strictly abide by the Constitution and laws, be faithful to their duties, strictly observe discipline, and remain honest and clean.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.StaffDiscipline`, namespace `CnLaw.Semantics.CommunityCorrections.StaffDiscipline`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 14 (staff discipline) | Strictly abides by Constitution and law ∧ faithful to duties ∧ strictly observes discipline ∧ honest and clean → Article 14 satisfied. | `art14_staff_discipline_iff`, `art14_staff_discipline_negated_iff`, `art14_staff_discipline_edges` |

**Outside this module.** The assessment of “Constitution and laws”, “faithful to duties”, “strictly observing discipline” and “honest and clean” — all determined by external norms or facts.

**Scope note.** Article 14 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StaffDiscipline`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StaffDiscipline.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第014条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-staff-discipline.json`](../../../../data/semantic_coverage/community-corrections-staff-discipline.json).

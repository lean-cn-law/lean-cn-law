## Community Corrections Law Art. 10: equipping and duties of staff

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 10: community correction institutions shall be equipped with dedicated State staff with professional knowledge such as law (hereinafter community correction institution staff), who perform law enforcement duties such as supervision, management, education and assistance.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.StaffEquipping`, namespace `CnLaw.Semantics.CommunityCorrections.StaffEquipping`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 10 (equipping dedicated State staff) | Equips dedicated State staff ∧ has professional knowledge such as law → equipping requirement satisfied. | `art10_staff_equipping_iff`, `art10_staff_equipping_negated_iff`, `art10_staff_equipping_edges` |
| Article 10 (supervision, education, assistance and enforcement duties) | Performs supervision ∧ education and assistance ∧ law enforcement duties → duty requirement satisfied. | `art10_staff_duties_iff`, `art10_staff_duties_negated_iff`, `art10_staff_duties_edges` |

**Outside this module.** The assessment of “dedicated State staff”, “professional knowledge such as law”, “law enforcement duties such as supervision, management, education and assistance” — all determined by external norms or facts.

**Scope note.** The equipping requirement of Article 10 is a two-way conjunction; the duty requirement is a three-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StaffEquipping`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StaffEquipping.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第010条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-staff-equipping.json`](../../../../data/semantic_coverage/community-corrections-staff-equipping.json).

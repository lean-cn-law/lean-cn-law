## Community Corrections Law Art. 32: notification of liberty-restricting measures

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 32: if a community correction subject is subject to detention, compulsory isolation for drug rehabilitation, criminal coercive measures or other liberty-restricting measures decided according to law, the relevant authorities shall promptly notify the community correction institution.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.LibertyRestrictionNotice`, namespace `CnLaw.Semantics.CommunityCorrections.LibertyRestrictionNotice`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 32 (notification of liberty restriction) | Subject has liberty-restricting measure (detention, compulsory isolation for drug rehabilitation, criminal coercive measure, etc.) ∧ relevant authorities timely notify institution → Article 32 satisfied. | `art32_liberty_restriction_notice_iff`, `art32_liberty_restriction_notice_negated_iff`, `art32_liberty_restriction_notice_edges` |

**Outside this module.** The assessment of “liberty-restricting measures”, “relevant authorities” and “promptly” — all determined by external norms or facts.

**Scope note.** Article 32 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LibertyRestrictionNotice`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LibertyRestrictionNotice.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第032条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-liberty-restriction-notice.json`](../../../../data/semantic_coverage/community-corrections-liberty-restriction-notice.json).

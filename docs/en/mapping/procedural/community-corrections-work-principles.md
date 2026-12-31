## Community Corrections Law Art. 3: work principles and objectives

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 3: community correction work adheres to combining supervision with education and assistance, combining specialized organs with social forces, adopting classified management and individualized correction, eliminating factors of possible recidivism by community correction subjects in a targeted manner, and helping them become law-abiding citizens.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.WorkPrinciples`, namespace `CnLaw.Semantics.CommunityCorrections.WorkPrinciples`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 3 (work principles and objectives) | Combines supervision with education ∧ combines specialized organs with social forces ∧ adopts classified management and individualized correction ∧ eliminates factors of possible recidivism ∧ helps become a law-abiding citizen → Article 3 requirement satisfied. | `art3_work_principles_iff`, `art3_work_principles_negated_iff`, `art3_work_principles_edges` |

**Outside this module.** The assessment and implementation of “supervision and education and assistance”, “specialized organs and social forces”, “classified management and individualized correction”, “factors of possible recidivism” and “law-abiding citizens” — all determined by external norms or facts.

**Scope note.** The work principles and objectives of Article 3 are a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.WorkPrinciples`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.WorkPrinciples.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第003条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-work-principles.json`](../../../../data/semantic_coverage/community-corrections-work-principles.json).

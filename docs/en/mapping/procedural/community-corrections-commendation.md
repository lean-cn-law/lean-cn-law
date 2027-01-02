## Community Corrections Law Art. 7: commendation and reward

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 7: organizations and individuals that make outstanding contributions in community correction work shall be commended and rewarded in accordance with relevant State regulations.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.Commendation`, namespace `CnLaw.Semantics.CommunityCorrections.Commendation`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 7 (commendation and reward) | Outstanding contribution in community correction work ∧ organization/individual ∧ commended/rewarded under State regulations → Article 7 satisfied. | `art7_commendation_iff`, `art7_commendation_negated_iff`, `art7_commendation_edges` |

**Outside this module.** The assessment of “outstanding contribution”, “organization or individual”, “under relevant State regulations” and “commendation and reward” — all determined by external norms or facts.

**Scope note.** Article 7 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Commendation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Commendation.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第007条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-commendation.json`](../../../../data/semantic_coverage/community-corrections-commendation.json).

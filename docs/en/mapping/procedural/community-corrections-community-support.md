## Community Corrections Law Art. 38: residents' and villagers' committees guiding volunteers and community residents

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 38: residents' committees and villagers' committees may guide volunteers and community residents, use community resources and adopt various forms to provide necessary education and assistance to community correction subjects with special difficulties.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.CommunitySupport`, namespace `CnLaw.Semantics.CommunityCorrections.CommunitySupport`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 38 (guiding volunteers and community residents) | Residents'/villagers' committee ∧ guides volunteers/community residents ∧ uses community resources ∧ various forms ∧ provides necessary education/assistance to subjects with special difficulties → Article 38 satisfied. | `art38_community_support_iff`, `art38_community_support_negated_iff`, `art38_community_support_edges` |

**Outside this module.** The assessment of “volunteers and community residents”, “community resources”, “various forms”, “subjects with special difficulties” and “necessary education and assistance” — all determined by external norms or facts.

**Scope note.** Article 38 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CommunitySupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CommunitySupport.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第038条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-community-support.json`](../../../../data/semantic_coverage/community-corrections-community-support.json).

## Community Corrections Law Art. 1: legislative purpose

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 1: this Law is enacted in accordance with the Constitution to advance and standardize community correction work, ensure the correct execution of criminal judgments, criminal rulings and temporary execution decisions outside prison, improve the quality of education and correction, promote the smooth reintegration of subjects into society, and prevent and reduce crime.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.LegislativePurpose`, namespace `CnLaw.Semantics.CommunityCorrections.LegislativePurpose`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1 (legislative purpose) | Advances/standardizes work ∧ ensures correct execution ∧ improves quality ∧ promotes reintegration ∧ prevents/reduces crime → Article 1 satisfied. | `art1_legislative_purpose_iff`, `art1_legislative_purpose_negated_iff`, `art1_legislative_purpose_edges` |

**Outside this module.** The assessment of “advancing and standardizing work”, “correct execution of decisions”, “quality of education and correction”, “smooth reintegration” and “preventing and reducing crime” — all determined by external norms or facts.

**Scope note.** Article 1 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LegislativePurpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LegislativePurpose.lean --check-downstream` (17 candidates: 17 valid, 0 invalid; killed 17/17, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第001条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-legislative-purpose.json`](../../../../data/semantic_coverage/community-corrections-legislative-purpose.json).

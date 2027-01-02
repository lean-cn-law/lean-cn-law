## Community Corrections Law Art. 45: termination of community correction

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 45: if a community correction subject is ruled to have suspension of sentence or parole revoked, is decided to be re-incarcerated, or dies, community correction terminates.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.Termination`, namespace `CnLaw.Semantics.CommunityCorrections.Termination`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 45 (termination of community correction) | Revocation of suspension/parole ∨ decided re-incarceration ∨ death of subject → termination ground satisfied. | `art45_termination_iff`, `art45_termination_negated_iff`, `art45_termination_edges` |

**Outside this module.** The assessment of “revocation of suspension or parole”, “re-incarceration” and “death” — all determined by external norms or facts.

**Scope note.** Article 45 is a three-way disjunction of termination grounds. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Termination`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Termination.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第045条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-termination.json`](../../../../data/semantic_coverage/community-corrections-termination.json).

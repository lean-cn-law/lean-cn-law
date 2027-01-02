## Community Corrections Law Art. 57: equal rights in schooling, advancement and employment, and non-discrimination

The [Community Corrections Law of the PRC](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html) (`cn_04_072`, adopted 2019-12-28, effective 2020-07-01), Article 57: minor subjects enjoy equal rights with other minors in returning to school, advancing to higher education and employment, and no unit or individual may discriminate against them. Discriminatory acts shall be handled according to law by education, human resources and social security departments, etc.

Module `CnLaw.Semantics.Procedural.CommunityCorrections.MinorEqualRights`, namespace `CnLaw.Semantics.CommunityCorrections.MinorEqualRights`. Distinct from the existing `CommunityCorrections` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 57 sentence 1 (equal rights) | In returning to school, advancing or employment ∧ enjoys equal rights ∧ no discrimination → sentence satisfied. | `art57_equal_rights_iff`, `art57_equal_rights_negated_iff`, `art57_equal_rights_edges` |
| Article 57 sentence 2 (discrimination handling) | Discriminatory act ∧ education/HR departments handle according to law → sentence satisfied. | `art57_discrimination_handling_iff`, `art57_discrimination_handling_negated_iff`, `art57_discrimination_handling_edges` |

**Outside this module.** The assessment of “returning to school, advancement and employment”, “equal rights”, “discriminatory act” and “education and HR departments” — all determined by external norms or facts.

**Scope note.** Sentence 1 of Article 57 is a three-way conjunction; sentence 2 is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorEqualRights`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorEqualRights.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_072/articles/第057条.md`; national coverage entries are in [`data/semantic_coverage/community-corrections-minor-equal-rights.json`](../../../../data/semantic_coverage/community-corrections-minor-equal-rights.json).

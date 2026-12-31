## Criminal Law Art. 1: legislative purpose and basis (declaratory provision)

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 1: in order to punish crime and protect the people, and in accordance with the Constitution, and in the light of the concrete experience and actual conditions of our country in fighting crime, this Law is formulated.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.LegislativePurposeCrime` · namespace `CnLaw.Semantics.CriminalLegislativePurpose`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1 (legislative purpose and basis, declaratory) | Punish crime ∧ protect the people ∧ based on the Constitution ∧ combining concrete experience and actual conditions → Article 1 purpose and basis requirement satisfied. | `art1_legislative_purpose_iff`, `art1_legislative_purpose_negated_iff`, `art1_legislative_purpose_edges` |

**Outside this module.** This module is an itemized check of a declaratory provision and produces no conviction or sentencing consequence; the interpretive assessment of “punish crime”, “protect the people”, “in accordance with the Constitution” and “concrete experience and actual conditions”, Article 2 (task), Articles 3–5 (basic principles) and specific provisions — all determined by external norms or facts.

**Scope note.** Article 1 is a declaratory legislative purpose and basis provision; the model only checks the conjunction of its four purposes and bases. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LegislativePurposeCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.LegislativePurposeCrime.lean --check-downstream` (13 candidates: 13 valid, 0 invalid; killed 13/13, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第001条.md`; national coverage entries are in [`data/semantic_coverage/criminal-legislative-purpose.json`](../../../../data/semantic_coverage/criminal-legislative-purpose.json).

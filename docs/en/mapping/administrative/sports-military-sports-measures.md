## Sports Law Art. 121: specific measures for military sports activities

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 121: specific measures for the Chinese People's Liberation Army and the Chinese People's Armed Police Force to carry out sports activities are formulated by the Central Military Commission in accordance with this Law.

Module `CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures`, namespace `CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 121 (military sports measures) | PLA and PAP carry out sports activities ∧ specific measures formulated by Central Military Commission per Law → Article 121 satisfied. | `art121_military_sports_measures_iff`, `art121_military_sports_measures_negated_iff`, `art121_military_sports_measures_edges` |

**Outside this module.** The assessment of military sports activities and formulation of specific measures — all determined by external norms or facts.

**Scope note.** Article 121 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.MilitarySportsMeasures.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第121条.md`; national coverage entries are in [`data/semantic_coverage/sports-military-sports-measures.json`](../../../../data/semantic_coverage/sports-military-sports-measures.json).

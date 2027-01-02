## Metrology Law Art. 32: supervision and management measures for military and defense science/industry metrology work

The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26), Article 32: supervision and management measures for the metrology work of the Chinese People's Liberation Army and the national defense science, technology and industry system are separately formulated by the State Council and the Central Military Commission in accordance with this Law.

Module `CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures`, namespace `CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures`. Distinct from the existing `Metrology` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 32 (military metrology measures) | PLA and defense science/industry system metrology work ∧ measures formulated by State Council and CMC per Law → Article 32 satisfied. | `art32_military_defense_metrology_measures_iff`, `art32_military_defense_metrology_measures_negated_iff`, `art32_military_defense_metrology_measures_edges` |

**Outside this module.** The assessment of military/defense metrology work and formulation of measures — all determined by external norms or facts.

**Scope note.** Article 32 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.MilitaryAndDefenseMetrologyMeasures.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_005/articles/第032条.md`; national coverage entries are in [`data/semantic_coverage/metrology-military-measures.json`](../../../../data/semantic_coverage/metrology-military-measures.json).

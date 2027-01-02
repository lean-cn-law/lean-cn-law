## Criminal Law Art. 96: definition of violating State regulations

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 96: “violating State regulations” as used in this Law means violating the laws and decisions enacted by the National People's Congress and its Standing Committee, or the administrative regulations formulated, administrative measures prescribed, or decisions and orders issued by the State Council.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ViolatingStateRegulationsCrime` · namespace `CnLaw.Semantics.CriminalViolatingStateRegulations`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 96 (violating State regulations) | Violates NPC and Standing Committee laws and decisions ∨ violates State Council administrative regulations, prescribed administrative measures, decisions and orders → violating State regulations. | `art96_violating_state_regulations_iff`, `art96_violating_state_regulations_negated_iff`, `art96_violating_state_regulations_edges` |

**Outside this module.** The assessment of “laws and decisions enacted by the National People's Congress and its Standing Committee” and “administrative regulations formulated, administrative measures prescribed, or decisions and orders issued by the State Council”; validity, hierarchy and application of specific normative documents — all determined by external norms or facts.

**Scope note.** Article 96 “violating State regulations” is a two-way alternative (or). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ViolatingStateRegulationsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ViolatingStateRegulationsCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第096条.md`; national coverage entries are in [`data/semantic_coverage/criminal-violating-state-regulations.json`](../../../../data/semantic_coverage/criminal-violating-state-regulations.json).

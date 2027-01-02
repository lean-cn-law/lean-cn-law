## Criminal Law Art. 90: adaptive or supplementary provisions for ethnic autonomous areas

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 90: where an ethnic autonomous area cannot fully apply the provisions of this Law, the people's congress of the autonomous region or province may, in light of the political, economic and cultural characteristics of the local ethnic groups and the basic principles of this Law, formulate adaptive or supplementary provisions and submit them to the Standing Committee of the National People's Congress for approval before implementation.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.EthnicAutonomyAdaptationCrime` · namespace `CnLaw.Semantics.CriminalEthnicAutonomyAdaptation`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 90 (adaptive or supplementary provisions) | Ethnic autonomous area cannot fully apply this Law ∧ people's congress of autonomous region or province formulates adaptive or supplementary provisions ∧ submitted to NPC Standing Committee for approval → provisions implemented. | `art90_adaptation_iff`, `art90_adaptation_negated_iff`, `art90_adaptation_edges` |

**Outside this module.** The assessment of “cannot fully apply this Law”, “people's congress of the autonomous region or province”, “political, economic and cultural characteristics of local ethnic groups”, “adaptive or supplementary provisions” and “approval before implementation”; the approval and implementation procedure — all determined by external norms or facts.

**Scope note.** The requirements of Article 90 are a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EthnicAutonomyAdaptationCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EthnicAutonomyAdaptationCrime.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第090条.md`; national coverage entries are in [`data/semantic_coverage/criminal-ethnic-autonomy-adaptation.json`](../../../../data/semantic_coverage/criminal-ethnic-autonomy-adaptation.json).

## Criminal Law Art. 35: deportation

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 35: deportation may be applied independently or as a supplementary punishment to a foreigner who has committed a crime.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DeportationCrime` · namespace `CnLaw.Semantics.CriminalDeportation`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 35 (deportation) | Foreigner ∧ committed a crime → deportation may be applied independently or as a supplementary punishment. | `art35_deportation_iff`, `art35_deportation_negated_iff`, `art35_deportation_edges` |

**Outside this module.** The assessment of “foreigner” and “committed a crime”; discretion between independent and supplementary application; interaction with the scope of Articles 6 to 12 — all determined by external norms or facts.

**Scope note.** The requirement of Article 35 is a two-way conjunction (discretionary “may”). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DeportationCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DeportationCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第035条.md`; national coverage entries are in [`data/semantic_coverage/criminal-deportation.json`](../../../../data/semantic_coverage/criminal-deportation.json).

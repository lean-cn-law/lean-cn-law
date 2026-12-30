## Criminal Law Art. 419: negligence causing damage to or loss of precious cultural relics

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 419: state organ personnel who are grossly negligent, causing damage to or loss of precious cultural relics, with serious consequences: up to three years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PreciousRelicsLossNegligenceCrime` · namespace `CnLaw.Semantics.CriminalPreciousRelicsLossNegligence`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 419 (elements) | State organ personnel are grossly negligent ∧ (causes damage to ∨ causes loss of precious cultural relics) ∧ serious consequences → elements established. | `art419_elements_iff`, `art419_elements_negated_iff`, `art419_elements_edges` |
| Article 419 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art419_fixed_term_bounds_iff`, `art419_fixed_term_bounds_negated_iff`, `art419_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “state organ personnel”, “gross negligence”, “precious cultural relics”, “damage”, “loss” and “serious consequences”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 419 are “state organ personnel are grossly negligent ∧ (damage ∨ loss of precious cultural relics) ∧ serious consequences”; the sanction is up to three years or criminal detention; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PreciousRelicsLossNegligenceCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PreciousRelicsLossNegligenceCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第419条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-precious-relics-loss-negligence.json`](../../../../data/semantic_coverage/criminal-precious-relics-loss-negligence.json).

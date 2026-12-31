## Criminal Law Art. 355-1: interfering with doping management

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 355-1: inducing, instigating or deceiving an athlete to use doping in major domestic or international sports competitions, or knowingly providing doping to an athlete participating in such competitions, in serious circumstances: up to three years or criminal detention, and fine. Organizing or forcing an athlete to use doping in major domestic or international sports competitions: punished more severely under the preceding paragraph.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DopingInterferenceCrime` · namespace `CnLaw.Semantics.CriminalDopingInterference`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 355-1 para. 1 (elements) | (Induces, instigates or deceives an athlete to use doping in major domestic/international competition ∨ provides doping knowing the athlete competes) ∧ serious circumstances → elements established. | `art355_1_elements_iff`, `art355_1_elements_negated_iff`, `art355_1_elements_edges` |
| Article 355-1 para. 1 fixed-term bounds | Up to three years = 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled. | `art355_1_fixed_term_bounds_iff`, `art355_1_fixed_term_bounds_negated_iff`, `art355_1_fixed_term_bounds_edges` |
| Article 355-1 para. 2 (heavier punishment) | Organizes or forces an athlete to use doping in major domestic/international competition → punished more severely under the preceding paragraph. | `art355_1_aggravated_conduct_iff`, `art355_1_aggravated_conduct_negated_iff`, `art355_1_aggravated_conduct_edges` |

**Outside this module.** The assessment of “doping”, “major domestic or international sports competitions”, “inducing, instigating or deceiving”, “knowingly”, “serious circumstances” and “organizing or forcing”; the extent of heavier punishment; criminal detention — all determined by external norms or facts.

**Scope note.** The para. 1 elements are (disjunction) ∧ serious circumstances; fixed-term months follow Articles 45 and 99 (6–36); para. 2 is the aggravated applicability rule for organizing or forcing. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DopingInterferenceCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.DopingInterferenceCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第355条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-doping-interference.json`](../../../../data/semantic_coverage/criminal-doping-interference.json).

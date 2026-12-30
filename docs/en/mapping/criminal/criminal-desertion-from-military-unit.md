## Criminal Law Art. 435: desertion from a military unit

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 435 (two paragraphs): paragraph 1 — violating military service regulations by deserting from one's unit, if the circumstances are serious: up to three years or criminal detention. Paragraph 2 — committing the crime of the preceding paragraph in wartime: three to seven years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DesertionFromMilitaryUnitCrime` · namespace `CnLaw.Semantics.CriminalDesertionFromMilitaryUnit`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 435 para. 1 (elements) | Violates military service regulations ∧ deserts from unit ∧ serious circumstances → elements established. | `art435_para1_elements_iff`, `art435_para1_elements_negated_iff`, `art435_para1_elements_edges` |
| Article 435 para. 1 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art435_para1_fixed_term_bounds_iff`, `art435_para1_fixed_term_bounds_negated_iff`, `art435_para1_fixed_term_bounds_edges` |
| Article 435 para. 2 (elements) | In wartime ∧ commits the crime of para. 1 → para. 2 established: three to seven years. | `art435_para2_elements_iff`, `art435_para2_elements_negated_iff`, `art435_para2_elements_edges` |
| Article 435 para. 2 fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art435_para2_fixed_term_bounds_iff`, `art435_para2_fixed_term_bounds_negated_iff`, `art435_para2_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “military service regulations”, “deserting from one's unit”, “serious circumstances” and “wartime”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention under para. 1 — all determined by external norms or facts.

**Scope note.** The two paragraphs of Article 435 are modeled separately: para. 1 has a three-way conjunction and up to three years or criminal detention; para. 2's conditions are “wartime ∧ crime of para. 1” with three to seven years; fixed-term months follow Articles 45 and 99 (6–36, 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DesertionFromMilitaryUnitCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DesertionFromMilitaryUnitCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第435条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-desertion-from-military-unit.json`](../../../../data/semantic_coverage/criminal-desertion-from-military-unit.json).

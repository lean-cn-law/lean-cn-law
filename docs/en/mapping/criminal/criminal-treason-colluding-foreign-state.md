## Criminal Law Art. 102: treason by colluding with a foreign state

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 102: colluding with a foreign state to endanger the sovereignty, territorial integrity and security of the PRC: life imprisonment or fixed-term imprisonment of ten years or more. Colluding with overseas institutions, organizations or individuals to commit the crime in the preceding paragraph is punished under the preceding paragraph. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.TreasonColludingForeignStateCrime` · namespace `CnLaw.Semantics.CriminalTreasonColludingForeignState`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 102 para. 1 (elements) | Colludes with a foreign state ∧ endangers the sovereignty, territorial integrity and security of the PRC → elements established. | `art102_elements_iff`, `art102_elements_negated_iff`, `art102_elements_edges` |
| Article 102 fixed-term bounds | Ten years or more, capped at fifteen years by Article 45, is 120 to 180 months (Article 99 inclusive); life imprisonment not modeled here. | `art102_fixed_term_bounds_iff`, `art102_fixed_term_bounds_negated_iff`, `art102_fixed_term_bounds_edges` |
| Article 102 para. 2 (elements) | Colludes with overseas institutions, organizations or individuals ∧ commits the crime in the preceding paragraph → punished under the preceding paragraph. | `art102_paragraph_two_elements_iff`, `art102_paragraph_two_elements_negated_iff`, `art102_paragraph_two_elements_edges` |

**Outside this module.** The assessment of “colluding with a foreign state”, “colluding with overseas institutions, organizations or individuals” and “endangering sovereignty, territorial integrity and security”; life imprisonment; surrender, meritorious service, combined punishment; sentencing discretion — all determined by external norms or facts.

**Scope note.** Paragraph 1 elements are a two-way conjunction with penalty of life imprisonment or ten years or more (the model covers only the ten-years-or-more fixed term, 120–180 months); paragraph 2 elements are “colludes with overseas institutions, organizations or individuals ∧ commits the crime in the preceding paragraph”, punished under paragraph 1. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TreasonColludingForeignStateCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TreasonColludingForeignStateCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第102条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-treason-colluding-foreign-state.json`](../../../../data/semantic_coverage/criminal-treason-colluding-foreign-state.json).

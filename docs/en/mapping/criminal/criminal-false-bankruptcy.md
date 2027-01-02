## Criminal Law Art. 162-2: false bankruptcy

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 162-2: a company or enterprise that, by concealing property, assuming fictitious debts or otherwise transferring or disposing of property, implements false bankruptcy and seriously harms the interests of creditors or others: the directly responsible persons in charge and other directly responsible personnel shall be sentenced to up to five years or criminal detention, and/or a fine of 20,000–200,000 yuan.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.FalseBankruptcyCrime` · namespace `CnLaw.Semantics.CriminalFalseBankruptcy`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 162-2 (elements) | Company/enterprise transfers or disposes of property by concealing property, assuming fictitious debts or other methods ∧ implements false bankruptcy ∧ seriously harms creditors or others → elements established. | `art162_2_elements_iff`, `art162_2_elements_negated_iff`, `art162_2_elements_edges` |
| Article 162-2 fixed-term bounds | Up to five years = 6–60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled. | `art162_2_fixed_term_bounds_iff`, `art162_2_fixed_term_bounds_negated_iff`, `art162_2_fixed_term_bounds_edges` |
| Article 162-2 fine bounds | 20,000–200,000 yuan (inclusive). | `art162_2_fine_bounds_iff`, `art162_2_fine_bounds_negated_iff`, `art162_2_fine_bounds_edges` |

**Outside this module.** The assessment of “concealing property, assuming fictitious debts or other methods of transferring or disposing of property”, “false bankruptcy”, “seriously harming creditors or others” and “directly responsible persons in charge”; sentencing discretion; criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 162-2 are a three-way conjunction; fixed-term months follow Articles 45 and 99 (6–60); the fine follows Article 99 (closed interval 20,000–200,000 yuan). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseBankruptcyCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.FalseBankruptcyCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第162条之二.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-false-bankruptcy.json`](../../../../data/semantic_coverage/criminal-false-bankruptcy.json).

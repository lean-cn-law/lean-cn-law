## Criminal Law Art. 185: financial institution staff misappropriating funds

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 185: staff of commercial banks, stock exchanges, futures exchanges, securities companies, futures brokerage companies, insurance companies or other financial institutions who, taking advantage of their position, misappropriate funds of their unit or of clients, are convicted and punished under Article 272. Where staff of State-owned commercial banks, stock exchanges, futures exchanges, securities companies, futures brokerage companies, insurance companies or other State-owned financial institutions, or persons delegated by such institutions to perform public duties in non-State-owned institutions referred to in the preceding paragraph, commit the act in the preceding paragraph, they are convicted and punished under Article 384.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.FinancialFundsMisappropriationCrime` · namespace `CnLaw.Semantics.CriminalFinancialFundsMisappropriation`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 185 para. 1 (elements) | Staff of commercial banks and other financial institutions ∧ takes advantage of position ∧ misappropriates unit or client funds → convicted and punished under Article 272. | `art185_elements_iff`, `art185_elements_negated_iff`, `art185_elements_edges` |
| Article 185 para. 2 (elements) | Staff of State-owned financial institutions or persons delegated to perform public duties in non-State-owned institutions ∧ commits the act in the preceding paragraph → convicted and punished under Article 384. | `art185_paragraph_two_elements_iff`, `art185_paragraph_two_elements_negated_iff`, `art185_paragraph_two_elements_edges` |

**Outside this module.** The assessment of “financial institution staff”, “taking advantage of position”, “misappropriating unit or client funds” and “persons delegated to perform public duties in non-State-owned institutions”; the quantitative standards and sentencing of Articles 272 and 384 — all determined by external norms or facts.

**Scope note.** The elements of Article 185 para. 1 are a three-way conjunction, with conviction and punishment referred to Article 272; para. 2 elements are a two-way conjunction, referred to Article 384. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FinancialFundsMisappropriationCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FinancialFundsMisappropriationCrime.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第185条.md`; national coverage entries are in [`data/semantic_coverage/criminal-financial-funds-misappropriation.json`](../../../../data/semantic_coverage/criminal-financial-funds-misappropriation.json).

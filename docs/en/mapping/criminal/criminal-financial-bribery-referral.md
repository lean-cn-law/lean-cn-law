## Criminal Law Art. 184: bribery by financial institution staff

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 184: bank or other financial institution staff who, in financial activities, solicit property from others or illegally accept property from others to seek benefits for them, or in violation of State regulations accept rebates or service fees under various names and keep them for themselves, are convicted and punished under Article 163. Where staff of State-owned financial institutions, or persons delegated by State-owned financial institutions to perform public duties in non-State-owned financial institutions, commit the act in the preceding paragraph, they are convicted and punished under Articles 385 and 386.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.FinancialBriberyReferralCrime` · namespace `CnLaw.Semantics.CriminalFinancialBriberyReferral`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 184 para. 1 (elements) | Bank or financial institution staff ∧ in financial activities ∧ solicits or illegally accepts property to seek benefits for others or takes rebates or service fees for self → convicted and punished under Article 163. | `art184_elements_iff`, `art184_elements_negated_iff`, `art184_elements_edges` |
| Article 184 para. 2 (elements) | Staff of State-owned financial institutions or persons delegated to perform public duties in non-State-owned financial institutions ∧ commits the act in the preceding paragraph → convicted and punished under Articles 385 and 386. | `art184_paragraph_two_elements_iff`, `art184_paragraph_two_elements_negated_iff`, `art184_paragraph_two_elements_edges` |

**Outside this module.** The assessment of “bank or financial institution staff”, “financial activities”, “soliciting or illegally accepting property to seek benefits for others”, “taking rebates or service fees for self” and “persons delegated to perform public duties in non-State-owned financial institutions”; the quantitative standards and sentencing of Articles 163, 385 and 386 — all determined by external norms or facts.

**Scope note.** The elements of Article 184 para. 1 are a three-way conjunction (the third aggregates the statutorily listed acts), with conviction and punishment referred to Article 163; para. 2 elements are a two-way conjunction, referred to Articles 385 and 386. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FinancialBriberyReferralCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FinancialBriberyReferralCrime.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第184条.md`; national coverage entries are in [`data/semantic_coverage/criminal-financial-bribery-referral.json`](../../../../data/semantic_coverage/criminal-financial-bribery-referral.json).

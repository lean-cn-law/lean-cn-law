## Criminal Law Art. 183: insurance company staff making false claims

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 183: insurance company staff who, taking advantage of their position, deliberately fabricate an insurance accident that never occurred to make a false claim and fraudulently obtain insurance money for themselves, are convicted and punished under Article 271. Where staff of State-owned insurance companies, or persons delegated by State-owned insurance companies to perform public duties in non-State-owned insurance companies, commit the act in the preceding paragraph, they are convicted and punished under Articles 382 and 383.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.InsuranceFalseClaimsCrime` · namespace `CnLaw.Semantics.CriminalInsuranceFalseClaims`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 183 para. 1 (elements) | Insurance company staff ∧ takes advantage of position ∧ fabricates an insurance accident for a false claim ∧ obtains insurance money for self → convicted and punished under Article 271. | `art183_elements_iff`, `art183_elements_negated_iff`, `art183_elements_edges` |
| Article 183 para. 2 (elements) | Staff of State-owned insurance companies or persons delegated to perform public duties in non-State-owned insurance companies ∧ commits the act in the preceding paragraph → convicted and punished under Articles 382 and 383. | `art183_paragraph_two_elements_iff`, `art183_paragraph_two_elements_negated_iff`, `art183_paragraph_two_elements_edges` |

**Outside this module.** The assessment of “insurance company staff”, “taking advantage of position”, “deliberately fabricating an insurance accident to make a false claim”, “obtaining insurance money for self”, “staff of State-owned insurance companies” and “persons delegated to perform public duties in non-State-owned insurance companies”; the quantitative standards and sentencing of Articles 271, 382 and 383 — all determined by external norms or facts.

**Scope note.** The elements of Article 183 para. 1 are a four-way conjunction, with conviction and punishment referred to Article 271; para. 2 elements are a two-way conjunction, referred to Articles 382 and 383. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InsuranceFalseClaimsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InsuranceFalseClaimsCrime.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第183条.md`; national coverage entries are in [`data/semantic_coverage/criminal-insurance-false-claims.json`](../../../../data/semantic_coverage/criminal-insurance-false-claims.json).

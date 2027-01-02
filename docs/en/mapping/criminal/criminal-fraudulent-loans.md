## Criminal Law Art. 175-1: fraudulently obtaining loans, bill acceptance or financial instruments

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 175-1: obtaining by deception loans, bill acceptance, letters of credit, letters of guarantee, etc. from a bank or other financial institution, causing major losses to the bank or other financial institution: up to three years or criminal detention, and/or a fine; causing especially major losses or other especially serious circumstances: three to seven years and a fine. Where a unit commits the crime in the preceding paragraph: the unit shall be fined and directly responsible personnel punished under the preceding paragraph.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentLoansCrime` · namespace `CnLaw.Semantics.CriminalFraudulentLoans`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 175-1 para. 1 (elements) | Uses deception ∧ obtains loans, bill acceptance, letters of credit, letters of guarantee, etc. from a bank or other financial institution → elements established. | `art175_1_elements_iff`, `art175_1_elements_negated_iff`, `art175_1_elements_edges` |
| Article 175-1 para. 1 (two penalty tiers) | Elements ∧ causes major loss ∧ not especially major loss or especially serious circumstances → up to three years or criminal detention, and/or fine; elements ∧ especially major loss or other especially serious circumstances → three to seven years and fine; the tiers are exclusive. | `art175_1_penalty_tiers_iff`, `art175_1_penalty_tiers_negated_iff`, `art175_1_penalty_tiers_exclusive`, `art175_1_penalty_tiers_edges` |
| Article 175-1 para. 1 fixed-term bounds | Basic 6–36 months; aggravated 36–84 months. | `art175_1_basic_fixed_term_bounds_iff`, `art175_1_aggravated_fixed_term_bounds_iff`, plus `*_negated_iff`/`*_edges` |
| Article 175-1 para. 2 (unit crime) | Unit commits para. 1 crime → unit fined and directly responsible personnel punished per para. 1. | `art175_1_unit_crime_iff`, `art175_1_unit_crime_negated_iff`, `art175_1_unit_crime_edges` |

**Outside this module.** The assessment of “deception”, “bank or other financial institution”, “especially major losses”, “other especially serious circumstances” and “directly responsible personnel in charge”; sentencing discretion; criminal detention — all determined by external norms or facts.

**Scope note.** The para. 1 elements are a two-way conjunction, the two penalty tiers are exclusive; fixed-term months follow Articles 45 and 99 (6–36, 36–84); para. 2 is unit crime. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentLoansCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.FraudulentLoansCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第175条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-fraudulent-loans.json`](../../../../data/semantic_coverage/criminal-fraudulent-loans.json).

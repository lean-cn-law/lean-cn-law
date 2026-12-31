## Criminal Law Art. 210-1: possessing forged invoices

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 210-1: knowingly possessing forged invoices, where the quantity is relatively large: up to two years, criminal detention or public surveillance, and a fine; where the quantity is huge: two to seven years and a fine. Where a unit commits the crime in the preceding paragraph: the unit shall be fined and directly responsible personnel punished under the preceding paragraph.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PossessingForgedInvoicesCrime` · namespace `CnLaw.Semantics.CriminalPossessingForgedInvoices`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 210-1 para. 1 (two penalty tiers) | Knowingly possesses forged invoices ∧ quantity relatively large ∧ not huge → up to two years, criminal detention or public surveillance, and fine; quantity huge → two to seven years and fine; the tiers are exclusive. | `art210_1_penalty_tiers_iff`, `art210_1_penalty_tiers_negated_iff`, `art210_1_penalty_tiers_exclusive`, `art210_1_penalty_tiers_edges` |
| Article 210-1 para. 1 fixed-term bounds | Basic 6–24 months; aggravated 24–84 months. | `art210_1_basic_fixed_term_bounds_iff`, `art210_1_aggravated_fixed_term_bounds_iff`, plus `*_negated_iff`/`*_edges` |
| Article 210-1 para. 2 (unit crime) | Unit commits para. 1 crime → unit fined and directly responsible personnel punished per para. 1. | `art210_1_unit_crime_iff`, `art210_1_unit_crime_negated_iff`, `art210_1_unit_crime_edges` |

**Outside this module.** The assessment of “knowingly possessing forged invoices”, “quantity relatively large”, “quantity huge” and “directly responsible personnel in charge”; sentencing discretion; criminal detention and public surveillance — all determined by external norms or facts.

**Scope note.** The para. 1 elements are “knowingly possesses” ∧ quantity tiers (exclusive); fixed-term months follow Articles 45 and 99 (6–24, 24–84); para. 2 is unit crime. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PossessingForgedInvoicesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.PossessingForgedInvoicesCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第210条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-possessing-forged-invoices.json`](../../../../data/semantic_coverage/criminal-possessing-forged-invoices.json).

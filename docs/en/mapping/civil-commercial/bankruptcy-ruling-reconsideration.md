## Enterprise Bankruptcy Law Art. 66: application for reconsideration of court rulings

The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01), Article 66: a creditor dissatisfied with a court ruling under Article 65(1), or a creditor representing at least one half of total unsecured claims dissatisfied with a ruling under Article 65(2), may apply to that court for reconsideration within 15 days of the ruling's announcement or receipt of notice; reconsideration does not suspend enforcement of the ruling.

The model captures the ratio exactly in fen: 0 < total unsecured claims and 2 × represented unsecured claims ≥ total; and the 15-day limit as applicationDays ≤ 15.

Module `CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration`, namespace `CnLaw.Semantics.Bankruptcy.RulingReconsideration`. Distinct from the existing `Bankruptcy` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 66 (reconsideration) | Qualifying creditor dissatisfied with Art. 65 ruling ∧ applies within 15 days ∧ reconsideration does not suspend enforcement → Article 66 satisfied. | `art66_ruling_reconsideration_iff`, `art66_ruling_reconsideration_negated_iff`, `art66_ruling_reconsideration_edges` |

**Outside this module.** The assessment of standing (creditor vs Article 65(1) ruling; creditor representing at least half of unsecured claims vs Article 65(2) ruling), 15-day period and non-suspension — all determined by external norms or facts.

**Scope note.** Article 66 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration.lean --check-downstream` (20 candidates: 20 killed, 0 survivors; 2 invalid mutants). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/enterprise_bankruptcy_law.md`, Article 66; national coverage entries are in [`data/semantic_coverage/bankruptcy-ruling-reconsideration.json`](../../../../data/semantic_coverage/bankruptcy-ruling-reconsideration.json).

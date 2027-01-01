## Enterprise Bankruptcy Law Art. 96: settlement ruling, announcement and exercise of secured rights

The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01), Article 96: where the people's court finds upon review that the settlement application conforms to this Law, it shall rule on settlement, make a public announcement, and convene a creditors' meeting to discuss the settlement agreement draft; holders of security rights over specific property of the debtor may exercise their rights from the date of the court's settlement ruling.

Module `CnLaw.Semantics.CivilCommercial.Bankruptcy.SettlementRulingAndSecuredRights`, namespace `CnLaw.Semantics.Bankruptcy.SettlementRulingAndSecuredRights`. Distinct from the existing `Bankruptcy` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 96(1) | Application conforms to Law ∧ rules settlement ∧ public announcement ∧ convenes creditors' meeting to discuss draft → Article 96(1) satisfied. | `art96_settlement_ruling_iff`, `art96_settlement_ruling_negated_iff`, `art96_settlement_ruling_edges` |
| Article 96(2) | Holder of security right over specific debtor property ∧ may exercise rights from settlement ruling date → Article 96(2) satisfied. | `art96_secured_rights_iff`, `art96_secured_rights_negated_iff`, `art96_secured_rights_edges` |

**Outside this module.** The assessment of application conformity, ruling, announcement, meeting convening, secured-right holders and timing of exercise — all determined by external norms or facts.

**Scope note.** Article 96 is verified in two paragraphs, each a conjunction. Both models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.SettlementRulingAndSecuredRights`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.SettlementRulingAndSecuredRights.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/enterprise_bankruptcy_law.md`, Article 96; national coverage entries are in [`data/semantic_coverage/bankruptcy-settlement-ruling.json`](../../../../data/semantic_coverage/bankruptcy-settlement-ruling.json).

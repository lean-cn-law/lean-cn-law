## Ship Tonnage Tax Law Art. 13: advance declaration guarantee and eligible collateral

The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01), Article 13: where a taxable ship is approved by customs for advance declaration and completes entry-exit formalities before arrival, the person in charge shall provide adequate security for performing the tonnage tax payment obligation; after arrival, it shall declare and pay tonnage tax per this Law. The following property and rights may serve as security: (1) RMB or freely convertible currency; (2) bills of exchange, promissory notes, checks, bonds, deposit certificates; (3) letters of guarantee from banks or non-bank financial institutions; (4) other property/rights recognized by customs according to law.

Module `CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee`, namespace `CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee`. Distinct from the existing `TonnageTax` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 13(1) | Approved advance declaration and completed formalities ∧ adequate security ∧ declares/pays after arrival → Article 13(1) satisfied. | `art13_advance_declaration_guarantee_iff`, `art13_advance_declaration_guarantee_negated_iff`, `art13_advance_declaration_guarantee_edges` |
| Article 13(2) | Property/right falls within one of the four listed categories → may serve as security; all four negated → may not. | `art13_guarantee_collateral_iff`, `art13_guarantee_collateral_negated_iff`, `art13_guarantee_collateral_edges` |

**Outside this module.** The assessment of advance declaration approval, adequacy of security, post-arrival declaration and each collateral category — all determined by external norms or facts.

**Scope note.** Article 13 is verified in two paragraphs: paragraph 1 is a three-way conjunction; paragraph 2 is a four-way disjunction. Both models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_051/articles/第013条.md`; national coverage entries are in [`data/semantic_coverage/tonnage-tax-advance-guarantee.json`](../../../../data/semantic_coverage/tonnage-tax-advance-guarantee.json).

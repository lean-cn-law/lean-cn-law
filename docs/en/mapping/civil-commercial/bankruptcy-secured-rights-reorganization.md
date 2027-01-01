## Enterprise Bankruptcy Law Art. 75: suspension of secured rights and borrowing security during reorganization

The Enterprise Bankruptcy Law of the PRC (`cn_03_020`, adopted 2006-08-27, effective 2007-06-01), Article 75: during the reorganization period, security rights over specific property of the debtor are suspended; however, where the collateral is likely to be damaged or significantly reduced in value, sufficient to harm the secured party's rights, the secured party may request the people's court to restore exercise of the security right; during reorganization, where the debtor or administrator borrows for continued business operation, security may be provided for the loan.

Module `CnLaw.Semantics.CivilCommercial.Bankruptcy.SecuredRightsInReorganization`, namespace `CnLaw.Semantics.Bankruptcy.SecuredRightsInReorganization`. Distinct from the existing `Bankruptcy` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 75(1) first sentence | Reorganization period ∧ security right over specific debtor property suspended → first sentence satisfied. | `art75_suspension_iff`, `art75_suspension_negated_iff`, `art75_suspension_edges` |
| Article 75(1) proviso | Reorganization period ∧ risk of damage/significant value decrease harming rights ∧ request court for restoration → proviso satisfied. | `art75_restoration_request_iff`, `art75_restoration_request_negated_iff`, `art75_restoration_request_edges` |
| Article 75(2) | Reorganization period ∧ debtor/administrator borrows for continued operation ∧ may set security for loan → Article 75(2) satisfied. | `art75_borrowing_security_iff`, `art75_borrowing_security_negated_iff`, `art75_borrowing_security_edges` |

**Outside this module.** The assessment of reorganization period, suspension, collateral risk, restoration requests and borrowing security — all determined by external norms or facts.

**Scope note.** Article 75 is verified in three parts, each a conjunction; the discretionary nature of “may provide security” is noted as a model input. All three models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.SecuredRightsInReorganization`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.SecuredRightsInReorganization.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/enterprise_bankruptcy_law.md`, Article 75; national coverage entries are in [`data/semantic_coverage/bankruptcy-secured-rights-reorganization.json`](../../../../data/semantic_coverage/bankruptcy-secured-rights-reorganization.json).

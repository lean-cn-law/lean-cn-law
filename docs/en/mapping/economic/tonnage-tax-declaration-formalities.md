## Ship Tonnage Tax Law Art. 7: declaration, license presentation and force majeure anchorage

The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01), Article 7: upon entry formalities, a taxable ship shall declare and pay tonnage tax and obtain a license, or present the license (or apply for electronic verification); upon exit formalities, it shall present the license (or apply for electronic verification); the person in charge applying for a license shall provide the nationality certificate or deposit certificate issued by the maritime department, and the ship tonnage certificate; where a taxable ship berths at a place without customs due to force majeure, the person in charge shall immediately report to the nearby customs and, after the force majeure is eliminated, declare and pay according to this Law.

Module `CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities`, namespace `CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities`. Distinct from the existing `TonnageTax` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 7(1) | Entry declaration/payment/license or verification ∧ exit license presentation or verification → Article 7(1) satisfied. | `art7_entry_exit_formalities_iff`, `art7_entry_exit_formalities_negated_iff`, `art7_entry_exit_formalities_edges` |
| Article 7(2) | Provides nationality certificate or deposit certificate ∧ tonnage certificate → Article 7(2) satisfied. | `art7_license_application_documents_iff`, `art7_license_application_documents_negated_iff`, `art7_license_application_documents_edges` |
| Article 7(3) | Force majeure anchorage at non-customs place ∧ immediate report to nearby customs ∧ declares/pays after elimination → Article 7(3) satisfied. | `art7_force_majeure_anchorage_iff`, `art7_force_majeure_anchorage_negated_iff`, `art7_force_majeure_anchorage_edges` |

**Outside this module.** The assessment of entry/exit formalities, application documents, force majeure, reporting and declaration — all determined by external norms or facts.

**Scope note.** Article 7 is verified in three paragraphs, each a conjunction. All three models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.DeclarationAndLicenseFormalities.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_051/articles/第007条.md`; national coverage entries are in [`data/semantic_coverage/tonnage-tax-declaration-formalities.json`](../../../../data/semantic_coverage/tonnage-tax-declaration-formalities.json).

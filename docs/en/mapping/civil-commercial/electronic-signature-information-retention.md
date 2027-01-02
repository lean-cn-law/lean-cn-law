## Electronic Signature Law Art. 24: Preservation of Certification-Related Information and Minimum Five-Year Retention Period

Article 24 of the PRC Electronic Signature Law (`cn_03_019`, adopted 2004-08-28, amended 2019-04-23) requires electronic certification service providers to properly preserve certification-related information for at least five years after the electronic signature certificate becomes invalid.

Module `CnLaw.Semantics.CivilCommercial.ElectronicSignature.InformationRetention`, namespace `CnLaw.Semantics.CivilCommercial.ElectronicSignature.InformationRetention`. It does not duplicate existing `ElectronicSignature` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 24 (five-year retention) | Properly preserve certification information ∧ retention at least five years after invalidation (`retentionYearsAfterCertificateInvalidation ≥ 5`) → Art. 24 holds. | `art24_information_retention_iff`, `art24_information_retention_negated_iff`, `art24_information_retention_edges` |

**Not included.** Specific findings on proper preservation and start of retention period are left to external facts or authoritative interpretation.

**Numeric modelling.** Retention is modeled by exact `Nat` years `retentionYearsAfterCertificateInvalidation` with condition `5 ≤ years` (year 5 included); boundary tests cover year 5 holds, year 4 negated, year 6 holds.

**Usage note.** Art. 24 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.InformationRetention`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/InformationRetention.lean --check-downstream` (9 candidates: 9 valid, 0 invalid; 9/9 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_019/articles/第024条.md`; national coverage registration is in [`data/semantic_coverage/electronic-signature-information-retention.json`](../../../../data/semantic_coverage/electronic-signature-information-retention.json).

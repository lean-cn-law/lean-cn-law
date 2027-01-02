## Ship Tonnage Tax Law Art. 11: supporting documents for tax exemption or license period extension

The Ship Tonnage Tax Law of the PRC (`cn_05_051`, adopted 2017-12-27, effective 2018-07-01), Article 11: ships conforming to Article 9(1)(5)–(9) or Article 10 shall provide legally effective supporting documents or use-relationship documents issued by maritime, fishery ship administration or other departments/agencies, stating the basis and reasons for tax exemption or extension of the tonnage tax license period.

Module `CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements`, namespace `CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements`. Distinct from the existing `TonnageTax` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 11 (supporting documents) | Meets Article 9(1)(5)–(9) or Article 10 ∧ provides legally effective document or use-relationship document ∧ states basis/reasons → Article 11 satisfied. | `art11_exemption_certificate_iff`, `art11_exemption_certificate_negated_iff`, `art11_exemption_certificate_edges` |

**Outside this module.** The assessment of ship qualification, supporting documents and stated grounds — all determined by external norms or facts.

**Scope note.** Article 11 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.TonnageTax.ExemptionCertificateRequirements.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_051/articles/第011条.md`; national coverage entries are in [`data/semantic_coverage/tonnage-tax-exemption-certificates.json`](../../../../data/semantic_coverage/tonnage-tax-exemption-certificates.json).

## Environmental Protection Tax Law Art. 21: Tax Authority Verification under Approved Calculation

Article 21 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) provides that where pollutant emission amounts are approved and calculated under Article 10 paragraph 4, the tax authority together with the ecology and environment department verifies the pollutant emission types, quantities and payable tax amount.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVerification`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVerification`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 21 | Where calculation under Art. 10 para. 4 holds, verification of types ∧ quantities ∧ payable tax amount by the tax authority together with the ecology and environment department must all hold; an unestablished condition is treated as not triggered. | `art21_iff`, `art21_negated_iff`, `art21_edges` |

**Not included.** Applicability of Art. 10 para. 4, verification conclusions and acts are left to external facts or authoritative interpretation; the verifying subjects are the tax authority together with the ecology and environment department, without separate subject-type gating.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxVerification`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxVerification.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第021条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-verification.json`](../../../../data/semantic_coverage/environmental-tax-verification.json).

## Environmental Protection Tax Law Art. 23: Legal Liability for Violating the Law

Article 23 of the PRC Environmental Protection Tax Law (`cn_05_049`, consolidated text as amended and effective 2025-10-28) provides that where taxpayers, tax authorities, ecology and environment departments and their staff violate this Law, legal liability is pursued according to the Tax Collection and Administration Law, the Environmental Protection Law and relevant laws and regulations.

Module `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxLiability`, namespace `CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxLiability`. It does not duplicate existing `EnvironmentalTaxDischarge` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 23 | Where taxpayers, tax authorities, ecology and environment departments and their staff violate this Law, legal liability must be pursued according to the listed and relevant laws and regulations; a non-violation is treated as not triggered. | `art23_iff`, `art23_negated_iff`, `art23_edges` |

**Not included.** Whether this Law is violated, the scope of the listed laws and regulations, and specific liability are left to external facts or authoritative interpretation; responsible subjects include taxpayers, tax authorities, ecology and environment departments and their staff.

**Usage note.** Uses the strong Kleene conditional norm model `condition.not.or consequence`; the model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxLiability.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_049/articles/第023条.md`; national coverage registration is in [`data/semantic_coverage/environmental-tax-liability.json`](../../../../data/semantic_coverage/environmental-tax-liability.json).

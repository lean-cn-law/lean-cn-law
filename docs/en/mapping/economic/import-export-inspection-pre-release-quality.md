## Import and Export Commodity Inspection Law Art. 20: Pre-release Quality Supervision and Inspection of Listed Export Commodities

Article 20 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) provides that inspection institutions may, as needed to facilitate foreign trade and per State regulations, conduct pre-release quality supervision and inspection on listed export commodities.

Module `CnLaw.Semantics.Economic.ImportExportInspection.PreReleaseQualityInspection`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.PreReleaseQualityInspection`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 20 (pre-release supervision) | Not listed export commodity ∨ institution may conduct per State regulations → Art. 20 holds. | `art20_pre_release_quality_inspection_iff`, `art20_pre_release_quality_inspection_negated_iff`, `art20_pre_release_quality_inspection_edges` |

**Not included.** Specific findings on listed export commodities, trade-facilitation need and pre-release quality supervision/inspection are left to external facts or authoritative interpretation; "may" is permissive.

**Usage note.** Art. 20 is conditional. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.PreReleaseQualityInspection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/PreReleaseQualityInspection.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第020条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-pre-release-quality.json`](../../../../data/semantic_coverage/import-export-inspection-pre-release-quality.json).

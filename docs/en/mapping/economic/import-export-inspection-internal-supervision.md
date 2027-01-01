## Import and Export Commodity Inspection Law Art. 30: Internal Supervision System and Separation/Restraint of Main Posts

Article 30 of the PRC Import and Export Commodity Inspection Law (`cn_05_008`, revised and effective 2021-04-29) requires establishing internal supervision systems to supervise staff enforcement, and clarifies and separates duties of main posts handling applications, inspection and certification/release.

Module `CnLaw.Semantics.Economic.ImportExportInspection.InternalSupervisionAndSeparation`, namespace `CnLaw.Semantics.Economic.ImportExportInspection.InternalSupervisionAndSeparation`. It does not duplicate existing `ImportExportInspection` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 30(1) (internal supervision) | Establish supervision system ∧ supervise enforcement activities → paragraph 1 holds. | `art30_internal_supervision_iff`, `art30_internal_supervision_negated_iff`, `art30_internal_supervision_edges` |
| Art. 30(2) (post separation) | Main post duties clear ∧ mutually separated/restrained → paragraph 2 holds. | `art30_post_separation_iff`, `art30_post_separation_negated_iff`, `art30_post_separation_edges` |

**Not included.** Specific findings on internal supervision, enforcement supervision and post duties are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect or erases existing defect-ledger leads for this Law.

**Validation.** `lake build CnLaw.Semantics.Economic.ImportExportInspection.InternalSupervisionAndSeparation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/InternalSupervisionAndSeparation.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_008/articles/第030条.md`; national coverage registration is in [`data/semantic_coverage/import-export-inspection-internal-supervision.json`](../../../../data/semantic_coverage/import-export-inspection-internal-supervision.json).

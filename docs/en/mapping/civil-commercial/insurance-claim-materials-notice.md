## Insurance Law Art. 22: Provision of Claim Evidence and Notice to Supplement

Article 22 of the PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24) provides for the claimant's duty to supply available evidence and materials and the insurer's duty to give a prompt one-time notice to supplement incomplete materials.

Module `CnLaw.Semantics.CivilCommercial.Insurance.ClaimMaterialsAndNotice`, namespace `CnLaw.Semantics.CivilCommercial.Insurance.ClaimMaterialsAndNotice`. It does not duplicate existing `Insurance` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 22(1) (supply of evidence) | Insurance accident occurs ∧ claim for indemnity or benefit under the contract ∧ supplies available relevant evidence and materials → paragraph 1 holds. | `art22_claim_materials_iff`, `art22_claim_materials_negated_iff`, `art22_claim_materials_edges` |
| Art. 22(2) (notice to supplement) | Insurer, per the contract, considers materials incomplete ∧ gives prompt one-time notice to supplement → paragraph 2 holds. | `art22_supplement_notice_iff`, `art22_supplement_notice_negated_iff`, `art22_supplement_notice_edges` |

**Not included.** Determining the insurance accident, the claim, available evidence, the insurer's view of incompleteness and the prompt one-time notice is left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimMaterialsAndNotice`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ClaimMaterialsAndNotice.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; 16/16 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_010/articles/第022条.md`; national coverage registration is in [`data/semantic_coverage/insurance-claim-materials-notice.json`](../../../../data/semantic_coverage/insurance-claim-materials-notice.json).

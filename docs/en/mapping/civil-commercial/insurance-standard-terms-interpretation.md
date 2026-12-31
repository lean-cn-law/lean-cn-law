## Insurance Law Art. 30: Interpretation of Standard Terms

Article 30 of the PRC Insurance Law (`cn_03_010`, amended and effective 2015-04-24) provides that disputed clauses in contracts using the insurer's standard terms are interpreted according to ordinary understanding, and where two or more interpretations exist, the court or arbitral tribunal shall adopt the interpretation favourable to the insured and beneficiary.

Module `CnLaw.Semantics.CivilCommercial.Insurance.StandardTermsInterpretation`, namespace `CnLaw.Semantics.CivilCommercial.Insurance.StandardTermsInterpretation`. It does not duplicate existing `Insurance` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 30 first sentence (ordinary understanding) | Contract uses the insurer's standard terms ∧ dispute over the clause ∧ interpreted per ordinary understanding → first sentence holds. | `art30_ordinary_understanding_iff`, `art30_ordinary_understanding_negated_iff`, `art30_ordinary_understanding_edges` |
| Art. 30 second sentence (interpretation favourable to insured and beneficiary) | Contract uses the insurer's standard terms ∧ two or more clause interpretations ∧ court or arbitral tribunal adopts an interpretation favourable to the insured and beneficiary → second sentence holds. | `art30_favorable_interpretation_iff`, `art30_favorable_interpretation_negated_iff`, `art30_favorable_interpretation_edges` |

**Not included.** Specific findings on standard terms, dispute, ordinary-understanding interpretation, multiple interpretations and favourable interpretation are left to external facts or authoritative interpretation.

**Usage note.** The sentences are modeled separately and share the complete quotation of Art. 30. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.Insurance.StandardTermsInterpretation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/StandardTermsInterpretation.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; 18/18 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_010/articles/第030条.md`; national coverage registration is in [`data/semantic_coverage/insurance-standard-terms-interpretation.json`](../../../../data/semantic_coverage/insurance-standard-terms-interpretation.json).

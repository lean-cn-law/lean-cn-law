## Patent Law Art. 42: Patent Terms and Term Compensation

Article 42 of the PRC Patent Law (`cn_03_003`, amended 2020-10-17, effective 2021-06-01) has three paragraphs: invention patents last 20 years, utility models 10 years and designs 15 years from the filing date; where an invention patent is granted after 4 years from filing and 3 years from the substantive examination request, term compensation is granted upon the patentee's request for unreasonable delay in grant not caused by the applicant; new drug-related invention patents receive compensation upon request, with compensation not exceeding 5 years and total effective term after marketing approval not exceeding 14 years.

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTermAndCompensation`, namespace `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTermAndCompensation`. It does not duplicate existing `PatentTerm` and other modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 42 para. 1 (invention) | Calculated from filing date ∧ term years = 20 → invention term holds. | `art42_invention_term_iff`, `art42_invention_term_negated_iff`, `art42_invention_term_edges` |
| Art. 42 para. 1 (utility model) | Calculated from filing date ∧ term years = 10 → utility model term holds. | `art42_utility_model_term_iff`, `art42_utility_model_term_negated_iff`, `art42_utility_model_term_edges` |
| Art. 42 para. 1 (design) | Calculated from filing date ∧ term years = 15 → design term holds. | `art42_design_term_iff`, `art42_design_term_negated_iff`, `art42_design_term_edges` |
| Art. 42 para. 2 | 4 years from filing ∧ 3 years from examination request ∧ patentee request ∧ unreasonable delay ∧ not applicant-caused → term compensation; unestablished preconditions not triggered. | `art42_paragraph2_iff`, `art42_paragraph2_negated_iff`, `art42_paragraph2_edges` |
| Art. 42 para. 3 | New drug marketing approval in China ∧ patentee request → compensation ∧ compensation ≤ 5 years ∧ total effective term after approval ≤ 14 years. | `art42_paragraph3_iff`, `art42_paragraph3_negated_iff`, `art42_paragraph3_edges` |

**Not included.** Determination of filing date, substantive examination request date, marketing approval and delay causes is left to external facts or authoritative interpretation; terms use exact Nat thresholds 20/10/15, 4/3, 5/14.

**Usage note.** Para. 1 uses three models; paras. 2–3 use conditional norms. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTermAndCompensation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentTermAndCompensation.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_003/articles/第042条.md`; national coverage registration is in [`data/semantic_coverage/patent-term-compensation.json`](../../../../data/semantic_coverage/patent-term-compensation.json).

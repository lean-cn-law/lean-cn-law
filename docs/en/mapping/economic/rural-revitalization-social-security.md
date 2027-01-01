## Rural Revitalization Promotion Law Art. 54: Coordinated Social Security and Social Assistance

Article 54 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) has three paragraphs: paragraph 1 requires improving the urban-rural coordinated social security system, establishing a sound safeguard mechanism, supporting rural management and service capacity, and establishing normal adjustment mechanisms for basic pension benefits and minimum standards; paragraph 2 supports farmers' enrolment in urban-rural resident basic pension and medical insurance and encourages eligible flexible-employment and agricultural industrialization workers to join employee social insurance; paragraph 3 promotes coordinated urban-rural minimum living guarantee systems, raises rural social assistance for persons in extreme poverty, strengthens care services for specified groups, and supports inclusive and mutual-aid elderly care in rural areas.

Module `CnLaw.Semantics.Economic.RuralRevitalization.SocialSecurity`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.SocialSecurity`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 54 para. 1 | All five social security tasks hold → para. 1 holds; any negation yields negation. | `art54_paragraph1_iff`, `art54_paragraph1_negated_iff`, `art54_paragraph1_edges` |
| Art. 54 para. 2 | Support for farmers' enrolment ∧ encouragement of eligible workers to join employee social insurance → para. 2 holds. | `art54_paragraph2_iff`, `art54_paragraph2_negated_iff`, `art54_paragraph2_edges` |
| Art. 54 para. 3 | All four assistance and care tasks hold → para. 3 holds. | `art54_paragraph3_iff`, `art54_paragraph3_negated_iff`, `art54_paragraph3_edges` |

**Not included.** Whether each task is performed, and the meaning of "in accordance with regulations", "eligible" and "social assistance such as ...", are left to external facts or authoritative interpretation; paragraph 2 is supportive and encouraging rather than a mandatory insurance obligation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.SocialSecurity`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/SocialSecurity.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第054条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-social-security.json`](../../../../data/semantic_coverage/rural-revitalization-social-security.json).

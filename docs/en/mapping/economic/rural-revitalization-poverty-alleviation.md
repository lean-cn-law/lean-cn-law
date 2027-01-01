## Rural Revitalization Promotion Law Art. 59: Assistance for Formerly Impoverished Areas and Poverty Relapse Prevention

Article 59 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) has two paragraphs: paragraph 1 requires governments at all levels to enhance the endogenous development capacity of formerly impoverished areas, establish long-term assistance mechanisms for low-income rural populations and underdeveloped areas, continuously promote their development, establish dynamic monitoring, early-warning and assistance mechanisms for populations at risk of returning to poverty, and achieve effective linkage between consolidating poverty alleviation achievements and rural revitalization; paragraph 2 requires the State to increase support for rural revitalization in old revolutionary areas, ethnic minority areas and border areas.

Module `CnLaw.Semantics.Economic.RuralRevitalization.PovertyAlleviation`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.PovertyAlleviation`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 59 para. 1 | All five consolidation and assistance tasks hold → para. 1 holds. | `art59_paragraph1_iff`, `art59_paragraph1_negated_iff`, `art59_paragraph1_edges` |
| Art. 59 para. 2 | Increased support in old revolutionary areas ∧ ethnic minority areas ∧ border areas → para. 2 holds. | `art59_paragraph2_iff`, `art59_paragraph2_negated_iff`, `art59_paragraph2_edges` |

**Not included.** Whether each task is performed, and the identification of formerly impoverished areas, low-income rural populations, underdeveloped areas, populations at risk of returning to poverty, old revolutionary areas, ethnic minority areas and border areas, are left to external facts or authoritative interpretation; paragraph 2 is modelled as three parallel area requirements and does not exclude differentiated State support policies.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.PovertyAlleviation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/PovertyAlleviation.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第059条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-poverty-alleviation.json`](../../../../data/semantic_coverage/rural-revitalization-poverty-alleviation.json).

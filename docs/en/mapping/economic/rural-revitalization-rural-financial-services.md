## Rural Revitalization Promotion Law Art. 65: Rural Financial Service System

Article 65 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) has four paragraphs covering the State's rural financial service system and inclusive finance, policy financial institutions' agricultural support, commercial banks' agricultural tasks, and localisation requirements for rural small and medium-sized financial institutions.

Module `CnLaw.Semantics.Economic.RuralRevitalization.RuralFinancialServices`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.RuralFinancialServices`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 65 para. 1 | All four rural financial system and policy tasks hold → para. 1 holds. | `art65_paragraph1_iff`, `art65_paragraph1_negated_iff`, `art65_paragraph1_edges` |
| Art. 65 para. 2 | Policy financial institution provides credit support and other financial services within business scope ∧ increases support → para. 2 holds. | `art65_paragraph2_iff`, `art65_paragraph2_negated_iff`, `art65_paragraph2_edges` |
| Art. 65 para. 3 | Combines functional positioning and strengths ∧ innovates products and models ∧ expands coverage ∧ increases credit scale ∧ provides financial services → para. 3 holds. | `art65_paragraph3_iff`, `art65_paragraph3_negated_iff`, `art65_paragraph3_edges` |
| Art. 65 para. 4 | Mainly serves local agriculture, rural areas and farmers ∧ newly added lendable funds mainly used for local agriculture and rural development → para. 4 holds. | `art65_paragraph4_iff`, `art65_paragraph4_negated_iff`, `art65_paragraph4_edges` |

**Not included.** Whether each task is performed, and the meaning of "multi-tier, wide-coverage and sustainable", "inclusive finance", "mainly" and "local agriculture, rural areas and farmers", are left to external facts or authoritative interpretation; "rural commercial banks, rural cooperative banks, rural credit cooperatives and other rural small and medium-sized financial institutions" in paragraph 4 is a non-exhaustive list and is not separately subject-type gated.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.RuralFinancialServices`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/RuralFinancialServices.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第065条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-rural-financial-services.json`](../../../../data/semantic_coverage/rural-revitalization-rural-financial-services.json).

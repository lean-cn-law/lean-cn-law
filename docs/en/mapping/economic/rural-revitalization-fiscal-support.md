## Rural Revitalization Promotion Law Art. 58: Agricultural Support System and Fiscal Investment Guarantee

Article 58 of the PRC Rural Revitalization Promotion Law (`cn_05_060`, adopted 2021-04-29, effective 2021-06-01) has three paragraphs: paragraph 1 requires the State to establish an agricultural support and protection system and a fiscal investment guarantee system for rural revitalization, and governments at or above the county level to prioritize fiscal investment and ensure continuous increases and alignment with objectives; paragraph 2 authorizes provincial governments to issue government bonds according to law for modern agricultural facilities and rural construction; paragraph 3 requires governments at all levels to improve long-term coordination of agriculture-related funds, strengthen fiscal supervision, implement budget performance management and improve fund-use efficiency.

Module `CnLaw.Semantics.Economic.RuralRevitalization.FiscalSupport`, namespace `CnLaw.Semantics.Economic.RuralRevitalization.FiscalSupport`. It does not duplicate existing `RuralRevitalization` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 58 para. 1 | All six agricultural support and fiscal investment tasks hold → para. 1 holds. | `art58_paragraph1_iff`, `art58_paragraph1_negated_iff`, `art58_paragraph1_edges` |
| Art. 58 para. 2 | Provincial government issues government bonds according to law ∧ proceeds used for modern agricultural facilities and rural construction → para. 2 holds. | `art58_paragraph2_iff`, `art58_paragraph2_negated_iff`, `art58_paragraph2_edges` |
| Art. 58 para. 3 | All four fund-management and performance tasks hold → para. 3 holds. | `art58_paragraph3_iff`, `art58_paragraph3_negated_iff`, `art58_paragraph3_edges` |

**Not included.** Whether each task is performed, and the meaning of "according to law", "modern agricultural facilities and rural construction" and "budget performance management", are left to external facts or authoritative interpretation; paragraph 2 is permissive ("may") rather than a mandatory issuance obligation.

**Usage note.** The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values; undetermined values propagate only where they can affect the result and never collapse into negation. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Economic.RuralRevitalization.FiscalSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/FiscalSupport.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_05_060/articles/第058条.md`; national coverage registration is in [`data/semantic_coverage/rural-revitalization-fiscal-support.json`](../../../../data/semantic_coverage/rural-revitalization-fiscal-support.json).

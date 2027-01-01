## Heroes and Martyrs Protection Law Art. 4: Protection Duties of Governments, Departments and Military and Budget

Article 4 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) provides for government protection and inclusion in spiritual civilisation, department duties at county level and above, military department work and budget inclusion.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.GovernmentProtectionDuties`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.GovernmentProtectionDuties`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 4(1) (government and civilisation) | Strengthen protection ∧ include publicity/promotion in spiritual civilisation → paragraph 1 holds. | `art4_government_protection_iff`, `art4_government_protection_negated_iff`, `art4_government_protection_edges` |
| Art. 4(2) (department duties) | Competent and other departments perform duties per law → paragraph 2 holds. | `art4_department_duties_iff`, `art4_department_duties_negated_iff`, `art4_department_duties_edges` |
| Art. 4(3) (military duties) | Military departments do protection work per regulations → paragraph 3 holds. | `art4_military_duties_iff`, `art4_military_duties_negated_iff`, `art4_military_duties_edges` |
| Art. 4(4) (budget) | County-level and above governments include funding in budget → paragraph 4 holds. | `art4_budget_iff`, `art4_budget_negated_iff`, `art4_budget_edges` |

**Not included.** Specific findings on government protection duties, department duties, military regulations and budget funding are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.GovernmentProtectionDuties`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/GovernmentProtectionDuties.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第004条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-government-protection.json`](../../../../data/semantic_coverage/heroes-martyrs-government-protection.json).

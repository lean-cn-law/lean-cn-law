## Intangible Cultural Heritage Law Art. 7: Responsibilities of Culture Departments and Other Departments

Article 7 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides in two paragraphs for the protection and preservation responsibilities of the State Council culture department and local culture departments, and of other relevant departments of county-level and above governments within their scope of duties.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.ResponsibleDepartments`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.ResponsibleDepartments`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 7(1) (culture departments) | State Council culture department responsible nationally ∧ county-level and above local culture departments responsible in their jurisdictions → paragraph 1 holds. | `art7_culture_department_responsibilities_iff`, `art7_culture_department_responsibilities_negated_iff`, `art7_culture_department_responsibilities_edges` |
| Art. 7(2) (other relevant departments) | Other relevant departments of county-level and above governments ∧ responsible within their duties for relevant heritage → paragraph 2 holds. | `art7_other_department_responsibilities_iff`, `art7_other_department_responsibilities_negated_iff`, `art7_other_department_responsibilities_edges` |

**Not included.** Specific findings on competent departments, scope of duties and matters handled are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ResponsibleDepartments`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ResponsibleDepartments.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; 12/12 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第007条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-responsible-departments.json`](../../../../data/semantic_coverage/intangible-heritage-responsible-departments.json).

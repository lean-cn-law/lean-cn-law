## Intangible Cultural Heritage Law Art. 44: Interface with Intellectual Property and Other Laws

Article 44 of the PRC Intangible Cultural Heritage Law (`cn_04_056`, adopted 2011-02-25, effective 2011-06-01) provides in two paragraphs that intellectual property issues in the use of intangible cultural heritage are governed by relevant laws and administrative regulations, and that special provisions of other laws and administrative regulations govern the protection of traditional medicine and traditional arts and crafts.

Module `CnLaw.Semantics.Administrative.IntangibleHeritage.IntellectualPropertyAndOtherLaws`, namespace `CnLaw.Semantics.Administrative.IntangibleHeritage.IntellectualPropertyAndOtherLaws`. It does not duplicate existing `IntangibleHeritage` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 44(1) (IP interface) | Use involves intellectual property ∧ applies relevant laws and administrative regulations → paragraph 1 holds. | `art44_intellectual_property_interface_iff`, `art44_intellectual_property_interface_negated_iff`, `art44_intellectual_property_interface_edges` |
| Art. 44(2) (other laws interface) | Protection of traditional medicine or craft art ∧ other laws or administrative regulations provide otherwise ∧ follows those provisions → paragraph 2 holds. | `art44_traditional_medicine_interface_iff`, `art44_traditional_medicine_interface_negated_iff`, `art44_traditional_medicine_interface_edges` |

**Not included.** Specific findings on intellectual property involvement, applicable laws and regulations, protection of traditional medicine or craft art and content of other provisions are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.IntellectualPropertyAndOtherLaws`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/IntellectualPropertyAndOtherLaws.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; 16/16 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_056/articles/第044条.md`; national coverage registration is in [`data/semantic_coverage/intangible-heritage-ip-other-laws.json`](../../../../data/semantic_coverage/intangible-heritage-ip-other-laws.json).

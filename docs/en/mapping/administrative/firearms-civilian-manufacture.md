## Firearms Control Law Arts. 16, 17, 18, 21, 22, 24: Civilian Firearms Manufacture, Distribution and Use Management (Thematic Batch)

This batch covers Art. 16 quota management (3 paragraphs), Art. 17 manufacture/distribution quota constraints, Art. 18 technical standards/marking and closed management (2 paragraphs), Art. 21 R&D and type approval, Art. 22 prohibition of imitation firearms, and Art. 24 user requirements.

Module `CnLaw.Semantics.Administrative.FirearmsControl.CivilianFirearms`, same namespace. It does not duplicate existing `FirearmsControl.*` modules or the Chapter 1 batch.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 16 (3 paras.) | Manufacture/distribution quota management ∧ annual manufacture quota proposal/determination/serial compilation/issuance ∧ annual distribution quota proposal/determination/issuance → each paragraph holds. | `art16_paragraph1_iff`, `art16_paragraph2_iff`, `art16_paragraph3_iff` |
| Art. 17 | Do not exceed manufacture quota ∧ hand all to designated distributors ∧ no direct sale ∧ distributors distribute designated enterprises' firearms within quota → Art. 17 holds. | `art17_iff`, `art17_negated_iff`, `art17_edges` |
| Art. 18 (2 paras.) | Strict technical standards ∧ no alteration of performance/structure ∧ cast factory name/type code/unified serial ∧ no unnumbered/duplicated/fake serials; closed management ∧ security measures ∧ prevent loss → each paragraph holds. | `art18_paragraph1_iff`, `art18_paragraph2_iff` |
| Art. 21 | State Council relevant business dept with public security dept organizes ∧ implements civilian firearms R&D and type approval → Art. 21 holds. | `art21_iff`, `art21_negated_iff`, `art21_edges` |
| Art. 22 | Prohibit manufacturing imitation firearms ∧ prohibit selling imitation firearms → Art. 22 holds. | `art22_iff`, `art22_negated_iff`, `art22_edges` |
| Art. 24 | Master performance ∧ comply with regulations ∧ lawful/safe use ∧ official firearm users specialized training → Art. 24 holds. | `art24_iff`, `art24_negated_iff`, `art24_edges` |

**Not included in this batch.** Arts. 39–42, 45–50 left for later batches; specific findings on quotas, technical standards, unified serial numbers, closed management and training are left to external facts or authoritative interpretation.

**Usage note.** All nine models give dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Administrative.FirearmsControl.CivilianFirearms`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/CivilianFirearms.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; 24/24 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation was checked verbatim against `corpus/national/cn_04_030/articles/第016、017、018、021、022、024条.md`; national coverage registration is in [`data/semantic_coverage/firearms-civilian-manufacture.json`](../../../../data/semantic_coverage/firearms-civilian-manufacture.json).

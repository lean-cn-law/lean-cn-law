## Heroes and Martyrs Protection Law Art. 29: Discipline and Criminal Liability for Official Misconduct

Article 29 of the PRC Heroes and Martyrs Protection Law (`cn_02_045`, adopted 2018-04-27, effective 2018-05-01) provides for disciplinary action against directly responsible personnel for abuse of power, dereliction of duty or self-dealing in protection work, and criminal liability if a crime is constituted.

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.OfficialMisconductAndDiscipline`, namespace `CnLaw.Semantics.Constitutional.HeroesMartyrs.OfficialMisconductAndDiscipline`. It does not duplicate existing `HeroesMartyrs` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 29 (three misconducts) | Any of abuse of power, dereliction, self-dealing → misconduct holds. | `art29_misconduct_iff`, `art29_misconduct_negated_iff`, `art29_misconduct_edges` |
| Art. 29 (discipline) | No misconduct ∨ disciplinary action per law → requirement holds. | `art29_disciplinary_action_iff`, `art29_disciplinary_action_negated_iff`, `art29_disciplinary_action_edges` |
| Art. 29 (criminal liability) | No crime ∨ criminal liability pursued when crime constituted → requirement holds. | `art29_criminal_liability_iff`, `art29_criminal_liability_negated_iff`, `art29_criminal_liability_edges` |

**Not included.** Specific findings on the three misconducts, discipline and crime elements are left to external facts or authoritative interpretation.

**Usage note.** Modeled by misconduct, discipline and criminal liability. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.OfficialMisconductAndDiscipline`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/OfficialMisconductAndDiscipline.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; 22/22 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_045/articles/第029条.md`; national coverage registration is in [`data/semantic_coverage/heroes-martyrs-official-misconduct-discipline.json`](../../../../data/semantic_coverage/heroes-martyrs-official-misconduct-discipline.json).

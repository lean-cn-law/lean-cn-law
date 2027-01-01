## Assembly Law Art. 4: Conditions and Limits for Exercising Rights

Article 4 of the PRC Law on Assemblies, Processions and Demonstrations (`cn_02_015`, amended and effective 2009-08-27) requires citizens, when exercising the rights of assembly, procession and demonstration, to observe the Constitution and laws, not oppose the fundamental principles established by the Constitution, and not harm State, social or collective interests or the lawful freedoms and rights of other citizens.

Module `CnLaw.Semantics.Constitutional.Assembly.RightsConditionsAndLimits`, namespace `CnLaw.Semantics.Constitutional.Assembly.RightsConditionsAndLimits`. It does not duplicate existing `Assembly` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 4 (conditions and limits) | Exercises assembly rights ∧ observes Constitution and laws ∧ does not oppose constitutional fundamental principles ∧ does not harm State, social, collective or others' rights → Art. 4 holds. | `art4_rights_conditions_and_limits_iff`, `art4_rights_conditions_and_limits_negated_iff`, `art4_rights_conditions_and_limits_edges` |

**Not included.** Specific findings on observance of law, opposition to fundamental principles and harm to interests are left to external facts or authoritative interpretation.

**Usage note.** Art. 4 is a conjunction of four requirements (including two prohibitions). The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.Assembly.RightsConditionsAndLimits`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/RightsConditionsAndLimits.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; 14/14 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_015/articles/第004条.md`; national coverage registration is in [`data/semantic_coverage/assembly-rights-conditions-limits.json`](../../../../data/semantic_coverage/assembly-rights-conditions-limits.json).

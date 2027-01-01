## Civil Procedure Law Art. 253: property inquiry and seizure, freezing, transfer and realization

The Civil Procedure Law of the PRC (`cn_09_003`, amended 2023, effective 2024-01-01), Article 253: where the person subject to enforcement fails to perform obligations under the execution notice, the people's court has the power to inquire with relevant units about the enforcee's deposits, bonds, stocks, fund shares and other property; to seize, freeze, transfer or realize the enforcee's property in light of different circumstances; and such property measures shall not exceed the scope of the obligations to be performed. Where the court decides to seize, freeze, transfer or realize property, it shall issue a ruling and an assistance-in-enforcement notice, which relevant units must handle.

Module `CnLaw.Semantics.Procedural.CivilProcedurePart1.PropertyInvestigationAndControl`, namespace `CnLaw.Semantics.Procedural.CivilProcedurePart2.PropertyInvestigationAndControl`. Distinct from the existing `CivilProcedurePart2` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 253(1) | Fails to perform per execution notice ∧ court inquiries property ∧ court seizes/freezes/transfers/realizes per circumstances ∧ measures do not exceed scope of obligations → Article 253(1) satisfied. | `art253_investigation_and_control_iff`, `art253_investigation_and_control_negated_iff`, `art253_investigation_and_control_edges` |
| Article 253(2) | Court decides property measure ∧ issues ruling ∧ issues assistance notice ∧ relevant units must handle → Article 253(2) satisfied. | `art253_ruling_and_assistance_iff`, `art253_ruling_and_assistance_negated_iff`, `art253_ruling_and_assistance_edges` |

**Outside this module.** The assessment of execution notices, property inquiry and control measures, scope limits, rulings and assistance procedures — all determined by external norms or facts.

**Scope note.** Article 253 is verified in two paragraphs, each a four-way conjunction. Both models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Procedural.CivilProcedurePart1.PropertyInvestigationAndControl`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CivilProcedurePart1.PropertyInvestigationAndControl.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_09_003/articles/第253条.md`; national coverage entries are in [`data/semantic_coverage/civil-procedure-property-investigation-control.json`](../../../../data/semantic_coverage/civil-procedure-property-investigation-control.json).

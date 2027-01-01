## People's Mediation Law Art. 2: Definition of People's Mediation

Article 2 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) defines people's mediation as activities in which people's mediation committees, through persuasion, guidance and other methods, encourage parties voluntarily to reach mediation agreements on the basis of equal consultation and resolve civil disputes.

Module `CnLaw.Semantics.Procedural.PeopleMediation.Definition`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.Definition`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 2 (definition) | Persuasion/guidance methods ∧ voluntary agreement on equal consultation ∧ resolve civil disputes → Art. 2 definition holds. | `art2_definition_iff`, `art2_definition_negated_iff`, `art2_definition_edges` |

**Not included.** Specific findings on committees, methods, voluntary agreement and civil disputes are left to external facts or authoritative interpretation.

**Usage note.** Art. 2 is a conjunction of three requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.Definition`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/Definition.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; 10/10 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第002条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-definition.json`](../../../../data/semantic_coverage/people-mediation-definition.json).

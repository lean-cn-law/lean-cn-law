## People's Mediation Law Art. 4: No Fees Charged for Mediating Civil Disputes

Article 4 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides that people's mediation committees shall not charge any fees for mediating civil disputes.

Module `CnLaw.Semantics.Procedural.PeopleMediation.NoFees`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.NoFees`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 4 (no fees) | Committees charge no fees for mediating civil disputes → Art. 4 holds. | `art4_no_fees_iff`, `art4_no_fees_negated_iff`, `art4_no_fees_edges` |

**Not included.** Specific findings on committees, civil disputes and fees are left to external facts or authoritative interpretation.

**Usage note.** Art. 4 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.NoFees`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/NoFees.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第004条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-no-fees.json`](../../../../data/semantic_coverage/people-mediation-no-fees.json).

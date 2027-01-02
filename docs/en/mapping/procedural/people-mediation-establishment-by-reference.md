## People's Mediation Law Art. 34: Establishment of People's Mediation Committees by Reference by Townships, Subdistricts, Social Organisations or Other Organisations

Article 34 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides that townships, subdistricts, social organisations or other organisations may, as needed, establish people's mediation committees with reference to relevant provisions of this Law to mediate civil disputes.

Module `CnLaw.Semantics.Procedural.PeopleMediation.EstablishmentByReference`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.EstablishmentByReference`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 34 (establishment by reference) | As needed establish committee with reference to Law ∧ mediate civil disputes → Art. 34 holds. | `art34_establishment_by_reference_iff`, `art34_establishment_by_reference_negated_iff`, `art34_establishment_by_reference_edges` |

**Not included.** Specific findings on establishing bodies, need, reference establishment and mediation are left to external facts or authoritative interpretation; "may" is permissive.

**Usage note.** Art. 34 is a conjunction of two requirements. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.EstablishmentByReference`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/EstablishmentByReference.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第034条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-establishment-by-reference.json`](../../../../data/semantic_coverage/people-mediation-establishment-by-reference.json).

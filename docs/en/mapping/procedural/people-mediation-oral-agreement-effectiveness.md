## People's Mediation Law Art. 30: Effectiveness Time of Oral Mediation Agreements

Article 30 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides that an oral mediation agreement takes effect from the date on which all parties reach the agreement.

Module `CnLaw.Semantics.Procedural.PeopleMediation.OralAgreementEffectiveness`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.OralAgreementEffectiveness`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 30 (oral agreement effectiveness) | Oral agreement effective from date all parties reach agreement → Art. 30 holds. | `art30_oral_agreement_effectiveness_iff`, `art30_oral_agreement_effectiveness_negated_iff`, `art30_oral_agreement_effectiveness_edges` |

**Not included.** Specific findings on oral agreement, date of agreement and effectiveness time are left to external facts or authoritative interpretation.

**Usage note.** Art. 30 has a single requirement. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.OralAgreementEffectiveness`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/OralAgreementEffectiveness.lean --check-downstream` (2 candidates: 2 valid, 0 invalid; 2/2 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第030条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-oral-agreement-effectiveness.json`](../../../../data/semantic_coverage/people-mediation-oral-agreement-effectiveness.json).

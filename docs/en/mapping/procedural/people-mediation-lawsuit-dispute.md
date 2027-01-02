## People's Mediation Law Art. 32: Right to Sue on Disputes over Performance or Content of Mediation Agreements

Article 32 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides that where, after a mediation agreement is reached, a dispute arises between the parties over its performance or content, either party may bring a lawsuit before the people's court.

Module `CnLaw.Semantics.Procedural.PeopleMediation.LawsuitOnAgreementDispute`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.LawsuitOnAgreementDispute`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 32 (right to sue) | No dispute over performance/content ∨ party may sue in people's court → Art. 32 holds. | `art32_lawsuit_on_agreement_dispute_iff`, `art32_lawsuit_on_agreement_dispute_negated_iff`, `art32_lawsuit_on_agreement_dispute_edges` |

**Not included.** Specific findings on disputes and right to sue are left to external facts or authoritative interpretation; "may" is permissive.

**Usage note.** Art. 32 is conditional. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.LawsuitOnAgreementDispute`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/LawsuitOnAgreementDispute.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第032条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-lawsuit-dispute.json`](../../../../data/semantic_coverage/people-mediation-lawsuit-dispute.json).

## People's Mediation Law Art. 28: Written Mediation Agreement, Oral Agreement and Recording of Content

Article 28 of the PRC People's Mediation Law (`cn_09_009`, adopted 2010-08-28, effective 2011-01-01) provides that upon reaching a mediation agreement through people's mediation, a written mediation agreement may be made; where parties deem a written agreement unnecessary, an oral agreement may be adopted; and mediators shall record the agreement's content.

Module `CnLaw.Semantics.Procedural.PeopleMediation.AgreementFormAndRecording`, namespace `CnLaw.Semantics.Procedural.PeopleMediation.AgreementFormAndRecording`. It does not duplicate existing `PeopleMediation` modules and uses the centralized `mediationFamily` edition family (`.enacted2010`).

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 28 first sentence (written agreement) | Upon reaching agreement, may make written mediation agreement → first sentence holds. | `art28_written_agreement_iff`, `art28_written_agreement_negated_iff`, `art28_written_agreement_edges` |
| Art. 28 second sentence first part (oral form) | Where parties deem written agreement unnecessary, may adopt oral form → requirement holds. | `art28_oral_agreement_iff`, `art28_oral_agreement_negated_iff`, `art28_oral_agreement_edges` |
| Art. 28 second sentence second part (recording) | Mediator records agreement content → requirement holds. | `art28_record_content_iff`, `art28_record_content_negated_iff`, `art28_record_content_edges` |

**Not included.** Specific findings on reaching agreement, writing necessity and recording content are left to external facts or authoritative interpretation; "may make" and "may adopt" are permissive norms.

**Usage note.** The sentences are modeled separately, sharing the complete Article 28 quotation. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Procedural.PeopleMediation.AgreementFormAndRecording`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/AgreementFormAndRecording.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_09_009/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/people-mediation-agreement-form-recording.json`](../../../../data/semantic_coverage/people-mediation-agreement-form-recording.json).

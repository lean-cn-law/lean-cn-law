## Diplomatic Privileges Regulations Art. 27: Priority of International Treaties and Diplomatic Privileges Agreements

Article 27 of the PRC Regulations on Diplomatic Privileges and Immunities (`cn_02_011`, adopted and effective 1986-09-05) provides in two paragraphs that where a treaty concluded or acceded to by China provides otherwise, the treaty applies (except clauses reserved by China), and where a diplomatic privileges and immunities agreement with a foreign State provides otherwise, the agreement applies.

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TreatyAndAgreementPriority`, namespace `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TreatyAndAgreementPriority`. It does not duplicate existing `DiplomaticPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 27(1) (treaty priority) | Treaty provides otherwise ∧ follows treaty provisions ∧ not a clause reserved by China → paragraph 1 holds. | `art27_treaty_priority_iff`, `art27_treaty_priority_negated_iff`, `art27_treaty_priority_edges` |
| Art. 27(2) (agreement priority) | Diplomatic privileges and immunities agreement provides otherwise ∧ follows agreement provisions → paragraph 2 holds. | `art27_agreement_priority_iff`, `art27_agreement_priority_negated_iff`, `art27_agreement_priority_edges` |

**Not included.** Specific findings on other treaty or agreement provisions, following them and reserved clauses are left to external facts or authoritative interpretation.

**Usage note.** The paragraphs are modeled separately. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.TreatyAndAgreementPriority`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/TreatyAndAgreementPriority.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; 16/16 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_011/articles/第027条.md`; national coverage registration is in [`data/semantic_coverage/diplomatic-privileges-treaty-agreement.json`](../../../../data/semantic_coverage/diplomatic-privileges-treaty-agreement.json).

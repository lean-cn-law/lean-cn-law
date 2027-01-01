## Consular Privileges Regulations Art. 23: Persons Enjoying Necessary Immunity and Inviolability During Transit or Stay

Article 23 of the PRC Regulations on Consular Privileges and Immunities (`cn_02_019`, adopted and effective 1990-10-30) provides that two categories of persons enjoy necessary immunity and inviolability during transit or stay in China.

Module `CnLaw.Semantics.Constitutional.ConsularPrivileges.TransitingPersons`, namespace `CnLaw.Semantics.Constitutional.ConsularPrivileges.TransitingPersons`. It does not duplicate existing `ConsularPrivileges` modules.

| Provision | Premises, result and boundary | Proof |
| --- | --- | --- |
| Art. 23 (transiting persons) | Belongs to item (1) or (2) → enjoys necessary immunity and inviolability during transit or stay. | `art23_transiting_persons_iff`, `art23_transiting_persons_negated_iff`, `art23_transiting_persons_edges` |

**Not included.** Specific findings on consular status, third-State transit and visas/passports are left to external facts or authoritative interpretation.

**Usage note.** Art. 23 items are disjunctive; the quotation includes the full list. The model gives dual iff characterisations for `.established` and `.negated` (#3066), which together exhaust the three values. Nothing here characterises a legislative defect.

**Validation.** `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.TransitingPersons`; `python scripts/check_semantics_conformance.py --base origin/main` (0 architectural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/TransitingPersons.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; 6/6 killed, 0 survived). Public theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_02_019/articles/第023条.md`; national coverage registration is in [`data/semantic_coverage/consular-privileges-transiting-persons.json`](../../../../data/semantic_coverage/consular-privileges-transiting-persons.json).

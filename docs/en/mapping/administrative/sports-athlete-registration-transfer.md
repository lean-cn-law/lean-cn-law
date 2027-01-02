## Sports Law Art. 45: athlete registration and transfer

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 45: the State guarantees athletes' right to choose registration and transfer according to law; athletes may register with individual sports associations and transfer in accordance with relevant provisions.

Module `CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer`, namespace `CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 45(1) | State guarantees athletes' right to choose registration and transfer → Article 45 satisfied. | `art45_athlete_registration_transfer_iff`, `art45_athlete_registration_transfer_negated_iff`, `art45_athlete_registration_transfer_edges` |
| Article 45(2) (supporting) | Athletes may register with individual sports associations and transfer per relevant provisions; article and paragraph pinned by theorem. | `art45_athlete_registration_transfer_iff`, `art45_supporting_provision` |

**Outside this module.** The assessment of the right to choose registration/transfer and registration/transfer rules — all determined by external norms or facts.

**Scope note.** Article 45 is a two-way conjunction; paragraph 2 is an enabling provision. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; killed 8/8, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第045条.md`; national coverage entries are in [`data/semantic_coverage/sports-athlete-registration-transfer.json`](../../../../data/semantic_coverage/sports-athlete-registration-transfer.json).

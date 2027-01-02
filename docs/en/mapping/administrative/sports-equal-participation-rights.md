## Sports Law Art. 5: equal right to participate in sports activities and special protection

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 5: the State guarantees citizens' equal right to participate in sports activities according to law, and gives special protection to the right of minors, women, the elderly, persons with disabilities and others to participate in sports activities.

Module `CnLaw.Semantics.Administrative.Sports.EqualParticipationRights`, namespace `CnLaw.Semantics.Administrative.Sports.EqualParticipationRights`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 5 (equal participation and special protection) | State guarantees citizens' equal right to participate ∧ special protection for specified groups' right to participate → Article 5 satisfied. | `art5_equal_participation_rights_iff`, `art5_equal_participation_rights_negated_iff`, `art5_equal_participation_rights_edges` |

**Outside this module.** The assessment of equal participation rights and special protection — all determined by external norms or facts.

**Scope note.** Article 5 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.EqualParticipationRights`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.EqualParticipationRights.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第005条.md`; national coverage entries are in [`data/semantic_coverage/sports-equal-participation-rights.json`](../../../../data/semantic_coverage/sports-equal-participation-rights.json).

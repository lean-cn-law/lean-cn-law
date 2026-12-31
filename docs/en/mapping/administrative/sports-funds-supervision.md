## Sports Law Art. 79: sports funds management and prohibition of embezzlement and diversion

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 79: relevant state departments shall strengthen the management of sports funds, and no unit or individual may embezzle, divert, intercept, withhold or privately divide sports funds.

Module `CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision`, namespace `CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 79 (funds management) | Relevant departments strengthen management of sports funds ∧ no embezzlement, diversion, interception, withholding or private distribution → Article 79 satisfied. | `art79_sports_funds_supervision_iff`, `art79_sports_funds_supervision_negated_iff`, `art79_sports_funds_supervision_edges` |

**Outside this module.** The assessment of funds management and prohibited conduct — all determined by external norms or facts; prohibited conduct is modelled as facts of non-occurrence.

**Scope note.** Article 79 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsFundsSupervision.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第079条.md`; national coverage entries are in [`data/semantic_coverage/sports-funds-supervision.json`](../../../../data/semantic_coverage/sports-funds-supervision.json).

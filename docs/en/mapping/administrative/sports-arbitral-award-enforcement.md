## Sports Law Art. 99: performance of sports arbitration awards and application for enforcement

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 99: the parties shall perform sports arbitration awards; if one party fails to perform, the other party may apply to the people's court for enforcement in accordance with the relevant provisions of the Civil Procedure Law of the PRC.

Module `CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement`, namespace `CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 99 (award performance and enforcement) | Parties shall perform awards ∧ other party may apply to court for enforcement per Civil Procedure Law if a party fails → Article 99 satisfied. | `art99_arbitral_award_enforcement_iff`, `art99_arbitral_award_enforcement_negated_iff`, `art99_arbitral_award_enforcement_edges` |

**Outside this module.** The assessment of the duty to perform awards and the right to apply for enforcement — all determined by external norms or facts.

**Scope note.** Article 99 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第099条.md`; national coverage entries are in [`data/semantic_coverage/sports-arbitral-award-enforcement.json`](../../../../data/semantic_coverage/sports-arbitral-award-enforcement.json).

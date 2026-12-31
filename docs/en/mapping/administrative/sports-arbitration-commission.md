## Sports Law Art. 93: establishment, composition and arbitrator panel of the Sports Arbitration Commission

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 93: the State Council sports administrative department organizes the establishment of the Sports Arbitration Commission in accordance with this Law and formulates sports arbitration rules; the Commission consists of representatives of the sports administrative department, sports social organizations, athletes, coaches and referees, as well as sports and legal experts, and its composition number shall be odd; the Commission shall maintain a panel of arbitrators, and specific qualifications of arbitrators are prescribed by the sports arbitration rules.

Module `CnLaw.Semantics.Administrative.Sports.ArbitrationCommission`, namespace `CnLaw.Semantics.Administrative.Sports.ArbitrationCommission`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 93(1) | State Council sports department organizes establishment ∧ formulates arbitration rules → Article 93 satisfied. | `art93_arbitration_commission_iff`, `art93_arbitration_commission_negated_iff`, `art93_arbitration_commission_edges` |
| Article 93(2),(3) (supporting) | Commission composed of designated representatives and experts ∧ odd composition ∧ arbitrator panel ∧ arbitrator qualifications per rules; article and paragraph pinned by theorem. | `art93_arbitration_commission_iff`, `art93_supporting_provisions` |

**Outside this module.** The assessment of establishment, rule-making, composition, odd number, panel and arbitrator qualifications — all determined by external norms or facts.

**Scope note.** Article 93 is a six-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.ArbitrationCommission`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ArbitrationCommission.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第093条.md`; national coverage entries are in [`data/semantic_coverage/sports-arbitration-commission.json`](../../../../data/semantic_coverage/sports-arbitration-commission.json).

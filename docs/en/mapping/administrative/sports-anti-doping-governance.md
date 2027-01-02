## Sports Law Art. 54: anti-doping system and comprehensive governance

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 54: the State establishes and improves the anti-doping system; sports administrative departments of people's governments at or above county level, together with health, education, public security, industry and information technology, commerce, drug regulation, transport, customs, agriculture, market regulation and other departments, implement comprehensive governance of doping issues.

Module `CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance`, namespace `CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 54(1) | State establishes and improves anti-doping system → Article 54 satisfied. | `art54_anti_doping_governance_iff`, `art54_anti_doping_governance_negated_iff`, `art54_anti_doping_governance_edges` |
| Article 54(2) (supporting) | County-level-or-above sports departments, with relevant departments, implement comprehensive governance on doping issues; article and paragraph pinned by theorem. | `art54_anti_doping_governance_iff`, `art54_supporting_provision` |

**Outside this module.** The assessment of the anti-doping system and comprehensive governance — all determined by external norms or facts.

**Scope note.** Article 54 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AntiDopingSystemAndGovernance.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; killed 8/8, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第054条.md`; national coverage entries are in [`data/semantic_coverage/sports-anti-doping-governance.json`](../../../../data/semantic_coverage/sports-anti-doping-governance.json).

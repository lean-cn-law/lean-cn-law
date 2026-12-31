## Sports Law Art. 63: Chinese Olympic Committee

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 63: the Chinese Olympic Committee is a sports organization whose main tasks are developing sports and promoting the Olympic Movement, and it represents China in international Olympic affairs.

Module `CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee`, namespace `CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 63 (Chinese Olympic Committee) | Sports organization for developing sports and Olympic Movement ∧ represents China in international Olympic affairs → Article 63 satisfied. | `art63_chinese_olympic_committee_iff`, `art63_chinese_olympic_committee_negated_iff`, `art63_chinese_olympic_committee_edges` |

**Outside this module.** The assessment of the organization's main tasks and representation in international Olympic affairs — all determined by external norms or facts.

**Scope note.** Article 63 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第063条.md`; national coverage entries are in [`data/semantic_coverage/sports-chinese-olympic-committee.json`](../../../../data/semantic_coverage/sports-chinese-olympic-committee.json).

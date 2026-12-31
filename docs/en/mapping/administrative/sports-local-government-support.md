## Sports Law Art. 20: local government support for national fitness activities

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 20: local people's governments at all levels and relevant departments shall provide necessary conditions for national fitness activities, and support and safeguard the carrying out of national fitness activities.

Module `CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport`, namespace `CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 20 (local support duty) | Local people's governments and relevant departments ∧ provide necessary conditions ∧ support and safeguard fitness activities → Article 20 satisfied. | `art20_local_government_support_iff`, `art20_local_government_support_negated_iff`, `art20_local_government_support_edges` |

**Outside this module.** The assessment of “necessary conditions” and “support and safeguard” — all determined by external norms or facts.

**Scope note.** Article 20 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.LocalGovernmentSupport.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第020条.md`; national coverage entries are in [`data/semantic_coverage/sports-local-government-support.json`](../../../../data/semantic_coverage/sports-local-government-support.json).

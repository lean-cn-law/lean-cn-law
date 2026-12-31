## Sports Law Art. 60: international anti-doping cooperation

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 60: in accordance with relevant international treaties concluded or acceded to, the State carries out international anti-doping cooperation and fulfills international anti-doping obligations.

Module `CnLaw.Semantics.Administrative.Sports.InternationalAntiDopingCooperation`, namespace `CnLaw.Semantics.Administrative.Sports.InternationalAntiDopingCooperation`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 60 (international cooperation) | Conduct international anti-doping cooperation per concluded or acceded treaties ∧ fulfill international anti-doping obligations → Article 60 satisfied. | `art60_international_anti_doping_cooperation_iff`, `art60_international_anti_doping_cooperation_negated_iff`, `art60_international_anti_doping_cooperation_edges` |

**Outside this module.** The assessment of relevant treaties, international cooperation and international obligations — all determined by external norms or facts.

**Scope note.** Article 60 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.InternationalAntiDopingCooperation`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.InternationalAntiDopingCooperation.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第060条.md`; national coverage entries are in [`data/semantic_coverage/sports-international-anti-doping-cooperation.json`](../../../../data/semantic_coverage/sports-international-anti-doping-cooperation.json).

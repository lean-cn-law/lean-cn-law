## Sports Law Art. 7: supporting sports development in designated regions

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 7: the State adopts measures such as fiscal support and assistance in building sports facilities to support the development of sports in old revolutionary base areas, ethnic minority areas, border areas and economically underdeveloped areas.

Module `CnLaw.Semantics.Administrative.Sports.RegionalSupport`, namespace `CnLaw.Semantics.Administrative.Sports.RegionalSupport`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 7 (supporting designated regions) | State adopts fiscal support, facility construction assistance and other measures ∧ supports sports development in old revolutionary base areas, ethnic minority areas, border areas and economically underdeveloped areas → Article 7 satisfied. | `art7_regional_support_iff`, `art7_regional_support_negated_iff`, `art7_regional_support_edges` |

**Outside this module.** The assessment of “fiscal support, assistance in building sports facilities and other measures” and of the designated regions — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 7 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.RegionalSupport`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.RegionalSupport.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第007条.md`; national coverage entries are in [`data/semantic_coverage/sports-regional-support.json`](../../../../data/semantic_coverage/sports-regional-support.json).

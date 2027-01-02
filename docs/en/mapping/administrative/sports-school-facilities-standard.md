## Sports Law Art. 32: school sports venue and facility standards and protection

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 32: schools shall configure sports venues, facilities and equipment in accordance with relevant state standards and regularly inspect, maintain and timely update them; school sports venues must meet the needs of sports activities and shall not be arbitrarily occupied or diverted to other uses.

Module `CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard`, namespace `CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 32(1) | Configure venues/facilities/equipment per national standards ∧ regularly inspect, maintain and update → Article 32 satisfied. | `art32_school_facilities_standard_iff`, `art32_school_facilities_standard_negated_iff`, `art32_school_facilities_standard_edges` |
| Article 32(2) (supporting) | Venues must meet sports activity needs ∧ no arbitrary occupation or diversion; article and paragraph pinned by theorem. | `art32_school_facilities_standard_iff`, `art32_supporting_provision` |

**Outside this module.** The assessment of national standards, inspection/maintenance/update, venue guarantees and prohibited occupation — all determined by external norms or facts.

**Scope note.** Article 32 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SchoolSportsFacilitiesStandard.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第032条.md`; national coverage entries are in [`data/semantic_coverage/sports-school-facilities-standard.json`](../../../../data/semantic_coverage/sports-school-facilities-standard.json).

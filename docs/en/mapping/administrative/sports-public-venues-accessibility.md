## Sports Law Art. 82: planning, procedures and accessibility of public sports venues and facilities

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 82: county-level-or-above local people's governments shall incorporate the construction of public sports venues and facilities in their regions into national economic and social development plans and territorial spatial plans, which shall not be altered without legal procedures; public sports venues' planning/design and completion acceptance shall solicit opinions from the sports administrative department of the same-level government; their design and construction shall meet national accessibility environment requirements and effectively satisfy the accessibility needs of the elderly, persons with disabilities and other specific groups.

Module `CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility`, namespace `CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 82(1) | Incorporate into development and territorial plans ∧ no alteration without legal procedure → Article 82 satisfied. | `art82_public_venues_planning_accessibility_iff`, `art82_public_venues_planning_accessibility_negated_iff`, `art82_public_venues_planning_accessibility_edges` |
| Article 82(2),(3) (supporting) | Solicit sports department opinions in design/acceptance ∧ meet national accessibility requirements ∧ satisfy specific groups' accessibility needs; article and paragraph pinned by theorem. | `art82_public_venues_planning_accessibility_iff`, `art82_supporting_provisions` |

**Outside this module.** The assessment of planning inclusion, procedure opinions and accessibility requirements — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 82 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PublicVenuesPlanningAccessibility.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第082条.md`; national coverage entries are in [`data/semantic_coverage/sports-public-venues-accessibility.json`](../../../../data/semantic_coverage/sports-public-venues-accessibility.json).

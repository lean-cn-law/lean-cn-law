## Sports Law Art. 86: use of idle resources for sports venues and opening of institutional sports venues

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 86: the State encourages the full and rational use of idle resources such as old factories, warehouses and old commercial facilities to build sports venues and facilities for citizens' daily fitness, and encourages and supports state organs, schools, enterprises and public institutions in opening their sports venues and facilities to the public.

Module `CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening`, namespace `CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 86 (idle resources and opening) | Encourage full/rational use of idle resources for fitness venues ∧ encourage/support institutions opening sports venues to public → Article 86 satisfied. | `art86_idle_resources_venue_opening_iff`, `art86_idle_resources_venue_opening_negated_iff`, `art86_idle_resources_venue_opening_edges` |

**Outside this module.** The assessment of idle resources and opening of institutional venues — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 86 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.IdleResourcesAndVenueOpening.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第086条.md`; national coverage entries are in [`data/semantic_coverage/sports-idle-resources-venue-opening.json`](../../../../data/semantic_coverage/sports-idle-resources-venue-opening.json).

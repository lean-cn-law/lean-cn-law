## Sports Law Art. 84: opening measures, preferential treatment and subsidies for public sports venues

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 84: management units of public sports venues and facilities shall disclose their measures for opening to the public and give preferential treatment to minors, the elderly, persons with disabilities and others; venues open free of charge or at low fees enjoy subsidies in accordance with relevant provisions.

Module `CnLaw.Semantics.Administrative.Sports.PublicVenueOpening`, namespace `CnLaw.Semantics.Administrative.Sports.PublicVenueOpening`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 84(1) | Disclose opening measures ∧ preferential treatment for minors, elderly, disabled etc. → Article 84 satisfied. | `art84_public_venue_opening_iff`, `art84_public_venue_opening_negated_iff`, `art84_public_venue_opening_edges` |
| Article 84(2) (supporting) | Free and low-fee venues enjoy subsidies per relevant provisions; article and paragraph pinned by theorem. | `art84_public_venue_opening_iff`, `art84_supporting_provision` |

**Outside this module.** The assessment of opening measures, preferential treatment groups and subsidies — all determined by external norms or facts; “etc.” is an open list.

**Scope note.** Article 84 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.PublicVenueOpening`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PublicVenueOpening.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第084条.md`; national coverage entries are in [`data/semantic_coverage/sports-public-venue-opening.json`](../../../../data/semantic_coverage/sports-public-venue-opening.json).

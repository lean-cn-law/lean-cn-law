## Sports Law Art. 83: supporting sports venues and facilities in residential communities

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 83: new construction, reconstruction and expansion of residential communities shall, in accordance with relevant state provisions, synchronously plan, design and construct supporting sports venues and facilities for residents' daily fitness.

Module `CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities`, namespace `CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 83 (community supporting facilities) | New/reconstructed/expanded residential community ∧ per state provisions ∧ synchronously plan, design and construct supporting fitness venues → Article 83 satisfied. | `art83_residential_community_facilities_iff`, `art83_residential_community_facilities_negated_iff`, `art83_residential_community_facilities_edges` |

**Outside this module.** The assessment of residential community types, state provisions and synchronous planning/construction requirements — all determined by external norms or facts.

**Scope note.** Article 83 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ResidentialCommunityFacilities.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第083条.md`; national coverage entries are in [`data/semantic_coverage/sports-residential-community-facilities.json`](../../../../data/semantic_coverage/sports-residential-community-facilities.json).

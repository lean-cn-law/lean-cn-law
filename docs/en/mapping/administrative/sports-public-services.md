## Sports Law Art. 6: basic public sports service system

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 6: the State expands the supply of public-interest and basic public sports services, promotes the equalization of basic public sports services, and gradually improves a basic public sports service system that covers all people, benefits all fairly, and integrates urban and rural areas.

Module `CnLaw.Semantics.Administrative.Sports.PublicSportsServices`, namespace `CnLaw.Semantics.Administrative.Sports.PublicSportsServices`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 6 (public sports services) | Expand public-interest and basic service supply ∧ promote equalization ∧ improve universal, inclusive, urban-rural integrated service system → Article 6 satisfied. | `art6_public_sports_services_iff`, `art6_public_sports_services_negated_iff`, `art6_public_sports_services_edges` |

**Outside this module.** The assessment of public sports service measures and system elements — all determined by external norms or facts.

**Scope note.** Article 6 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.PublicSportsServices`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PublicSportsServices.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第006条.md`; national coverage entries are in [`data/semantic_coverage/sports-public-services.json`](../../../../data/semantic_coverage/sports-public-services.json).

## Sports Law Art. 80: government purchase of public sports services

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 80: the State supports providing public sports services through government service purchases and improving the level of public sports services.

Module `CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices`, namespace `CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 80 (government service purchase) | State supports providing public sports services through government purchase ∧ improve public sports service level → Article 80 satisfied. | `art80_government_purchase_services_iff`, `art80_government_purchase_services_negated_iff`, `art80_government_purchase_services_edges` |

**Outside this module.** The assessment of government purchase methods and public sports service level — all determined by external norms or facts.

**Scope note.** Article 80 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.GovernmentPurchaseServices.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第080条.md`; national coverage entries are in [`data/semantic_coverage/sports-government-purchase-services.json`](../../../../data/semantic_coverage/sports-government-purchase-services.json).

## Criminal Law Art. 442: unauthorized sale or transfer of military real estate

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 442: violating regulations by selling or transferring military real estate without authorization, if the circumstances are serious: for the directly responsible persons, up to three years or criminal detention; if the circumstances are especially serious: three to ten years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryRealEstateDisposalCrime` · namespace `CnLaw.Semantics.CriminalMilitaryRealEstateDisposal`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 442 (elements) | Violates regulations ∧ (sells ∨ transfers military real estate without authorization) ∧ serious circumstances → elements established (punishable subject: directly responsible persons). | `art442_elements_iff`, `art442_elements_negated_iff`, `art442_elements_edges` |
| Article 442 (two penalty tiers) | Elements established ∧ not especially serious circumstances → basic tier (up to three years or criminal detention); elements established ∧ especially serious circumstances → aggravated tier (three to ten years); the tiers are exclusive. | `art442_penalty_tiers_iff`, `art442_penalty_tiers_negated_iff`, `art442_penalty_tiers_exclusive`, `art442_penalty_tiers_edges` |
| Article 442 basic fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art442_basic_fixed_term_bounds_iff`, `art442_basic_fixed_term_bounds_negated_iff`, `art442_basic_fixed_term_bounds_edges` |
| Article 442 aggravated fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art442_aggravated_fixed_term_bounds_iff`, `art442_aggravated_fixed_term_bounds_negated_iff`, `art442_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “regulations”, “military real estate”, “selling without authorization”, “transferring without authorization”, “serious circumstances”, “especially serious circumstances” and “directly responsible persons”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 442 are “violates regulations ∧ (sells ∨ transfers military real estate without authorization) ∧ serious circumstances”; the penalty has a basic and an especially-serious tier (mutually exclusive); the punishable subject is the directly responsible persons; fixed-term months follow Articles 45 and 99 (6–36, 36–120). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitaryRealEstateDisposalCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitaryRealEstateDisposalCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第442条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-military-real-estate-disposal.json`](../../../../data/semantic_coverage/criminal-military-real-estate-disposal.json).

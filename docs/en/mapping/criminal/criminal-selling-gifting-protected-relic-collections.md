## Criminal Law Art. 327: illegally selling or privately giving cultural relic collections

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 327: violating cultural relics protection regulations, where state-owned museums, libraries or other units sell or privately give state-protected cultural relic collections to non-state-owned units or individuals — a fine on the unit, and up to three years or criminal detention for the directly responsible persons in charge and other directly responsible persons. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.SellingGiftingProtectedRelicCollectionsCrime` · namespace `CnLaw.Semantics.CriminalSellingGiftingProtectedRelicCollections`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 327 (elements) | Violates cultural relics protection regulations ∧ is a state-owned museum, library or other unit ∧ (sells a state-protected cultural relic collection ∨ privately gives such a collection to a non-state-owned unit or an individual) → elements established. | `art327_elements_iff`, `art327_elements_negated_iff`, `art327_elements_edges` |
| Article 327 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and the fine on the unit not modeled here. | `art327_fixed_term_bounds_iff`, `art327_fixed_term_bounds_negated_iff`, `art327_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “cultural relics protection regulations”, “state-owned museums, libraries or other units”, “state-protected cultural relic collections”, “non-state-owned units or individuals” and “directly responsible persons in charge and other directly responsible persons”, and the amount of fines; surrender, meritorious service, combined punishment and sentencing discretion — all determined by external norms or facts.

**Element test.** A negated violation or a negated institutional requirement rules out the elements, as does negation of both sale and private gift. With the first two conditions established, either act suffices even if the other is undetermined. All remaining cases are undetermined. The model specifies a recipient for gifts only. The scope of the purchaser condition remains open for legal review.

**Scope note.** Article 327 applies only to state-owned museums, libraries and other units; a fine is imposed on the unit and the directly responsible persons are punished; the elements are “violates cultural relics protection regulations ∧ unit subject ∧ (sells ∨ privately gives to non-state-owned units or individuals)”; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SellingGiftingProtectedRelicCollectionsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (see CI for the commit); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SellingGiftingProtectedRelicCollectionsCrime.lean --check-downstream --max-mutants-per-module 0` (27 candidates generated, 27 selected, 27 evaluated, all valid and killed). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第327条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-selling-gifting-protected-relic-collections.json`](../../../../data/semantic_coverage/criminal-selling-gifting-protected-relic-collections.json).

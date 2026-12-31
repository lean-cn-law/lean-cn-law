## Criminal Law Art. 234-1: organizing the sale of human organs and related referrals

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 234-1: organizing others to sell human organs: up to five years and fine; in serious circumstances: five years or more, fine or confiscation of property. Removing a person's organs without consent, removing organs of a person under eighteen, or forcing or deceiving another into donating organs: convicted and punished under Articles 234 and 232. Removing organs from a corpse against the deceased's wish, or where the deceased gave no consent and State regulations are violated and the wish of close relatives is contravened: convicted and punished under Article 302.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.OrganSellingCrime` · namespace `CnLaw.Semantics.CriminalOrganSelling`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 234-1 para. 1 (two penalty tiers) | Organizes others to sell organs ∧ not serious → up to five years and fine; serious → five years or more, fine or confiscation (confiscation not modeled); the tiers are exclusive. | `art234_1_penalty_tiers_iff`, `art234_1_penalty_tiers_negated_iff`, `art234_1_penalty_tiers_exclusive`, `art234_1_penalty_tiers_edges` |
| Article 234-1 para. 1 fixed-term bounds | Basic 6–60 months; aggravated 60–180 months (Article 45 fifteen-year ceiling). | `art234_1_basic_fixed_term_bounds_iff`, `art234_1_aggravated_fixed_term_bounds_iff`, plus `*_negated_iff`/`*_edges` |
| Article 234-1 para. 2 (referral) | Removes organs without consent ∨ removes organs from a person under 18 ∨ forces or deceives donation → convicted and punished under Articles 234 and 232. | `art234_1_paragraph_two_referral_iff`, `art234_1_paragraph_two_referral_negated_iff`, `art234_1_paragraph_two_referral_edges` |
| Article 234-1 para. 2 (age requirement) | Removes organs ∧ donor age < 18 → “removing organs from a person under 18”. | `art234_1_minor_organ_removal_iff`, `art234_1_minor_organ_removal_negated_iff`, `art234_1_minor_organ_removal_edges` |
| Article 234-1 para. 3 (referral) | Against deceased's wish ∨ (no consent before death ∧ violates State regulations ∧ against close relatives' wish) → convicted and punished under Article 302. | `art234_1_paragraph_three_referral_iff`, `art234_1_paragraph_three_referral_negated_iff`, `art234_1_paragraph_three_referral_edges` |

**Outside this module.** The assessment of “organizing others to sell organs”, “serious circumstances”, “without consent”, “forcing or deceiving”, “wish before death”, “violating State regulations” and “close relatives”; the elements and penalties of Articles 234, 232 and 302 — all determined by external norms or facts.

**Scope note.** The para. 1 basic and serious tiers are exclusive; fixed-term months follow Articles 45 and 99 (6–60, 60–180); para. 2 is a three-way disjunction and para. 3 refers to Article 302; “under eighteen” has a separate numeric age model. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganSellingCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OrganSellingCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第234条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-organ-selling.json`](../../../../data/semantic_coverage/criminal-organ-selling.json).

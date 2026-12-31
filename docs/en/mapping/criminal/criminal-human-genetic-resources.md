## Criminal Law Art. 334-1: illegally collecting human genetic resources or smuggling human genetic resource materials

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 334-1: violating relevant State regulations, illegally collecting China's human genetic resources or illegally transporting, mailing or carrying human genetic resource materials out of China, endangering public health or public interest, in serious circumstances: up to three years, criminal detention or public surveillance, and/or a fine; in especially serious circumstances: three to seven years and a fine.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.HumanGeneticResourcesCrime` · namespace `CnLaw.Semantics.CriminalHumanGeneticResources`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 334-1 (elements) | Violates State regulations ∧ illegally collects China's human genetic resources or illegally transports/mails/carries genetic resource materials out of China ∧ harms public health or public interest ∧ serious circumstances → elements established. | `art334_1_elements_iff`, `art334_1_elements_negated_iff`, `art334_1_elements_edges` |
| Article 334-1 (two penalty tiers) | Elements ∧ not especially serious → up to three years, criminal detention or public surveillance, and/or fine; elements ∧ especially serious → three to seven years and fine; the tiers are exclusive. | `art334_1_penalty_tiers_iff`, `art334_1_penalty_tiers_negated_iff`, `art334_1_penalty_tiers_exclusive`, `art334_1_penalty_tiers_edges` |
| Article 334-1 fixed-term bounds | Basic 6–36 months; aggravated 36–84 months. | `art334_1_basic_fixed_term_bounds_iff`, `art334_1_aggravated_fixed_term_bounds_iff`, plus `*_negated_iff`/`*_edges` |

**Outside this module.** The assessment of “violating State regulations”, “collecting China's human genetic resources or transporting/mailing/carrying materials out of China”, “endangering public health or public interest”, “serious circumstances” and “especially serious circumstances”; sentencing discretion; criminal detention and public surveillance — all determined by external norms or facts.

**Scope note.** The elements of Article 334-1 are a four-way conjunction, the two penalty tiers are exclusive; fixed-term months follow Articles 45 and 99 (6–36, 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HumanGeneticResourcesCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.HumanGeneticResourcesCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第334条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-human-genetic-resources.json`](../../../../data/semantic_coverage/criminal-human-genetic-resources.json).

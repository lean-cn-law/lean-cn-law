## Criminal Law Art. 336-1: illegally implanting gene-edited or cloned embryos

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 336-1: implanting a gene-edited or cloned human embryo into a human or animal body, or a gene-edited or cloned animal embryo into a human body, in serious circumstances: up to three years or criminal detention, and a fine; in especially serious circumstances: three to seven years and a fine.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.GeneEditedEmbryosCrime` · namespace `CnLaw.Semantics.CriminalGeneEditedEmbryos`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 336-1 (elements) | Implants a gene-edited or cloned human embryo into a human or animal body, or a gene-edited or cloned animal embryo into a human body ∧ serious circumstances → elements established. | `art336_1_elements_iff`, `art336_1_elements_negated_iff`, `art336_1_elements_edges` |
| Article 336-1 (two penalty tiers) | Elements ∧ not especially serious → up to three years or criminal detention, and fine; elements ∧ especially serious → three to seven years and fine; the tiers are exclusive. | `art336_1_penalty_tiers_iff`, `art336_1_penalty_tiers_negated_iff`, `art336_1_penalty_tiers_exclusive`, `art336_1_penalty_tiers_edges` |
| Article 336-1 fixed-term bounds | Basic 6–36 months; aggravated 36–84 months. | `art336_1_basic_fixed_term_bounds_iff`, `art336_1_aggravated_fixed_term_bounds_iff`, plus `*_negated_iff`/`*_edges` |

**Outside this module.** The assessment of “gene-edited or cloned human embryo”, “implanting into a human or animal body”, “animal embryo into a human body”, “serious circumstances” and “especially serious circumstances”; sentencing discretion; criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 336-1 are a two-way conjunction, the two penalty tiers are exclusive; fixed-term months follow Articles 45 and 99 (6–36, 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GeneEditedEmbryosCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.GeneEditedEmbryosCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第336条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-gene-edited-embryos.json`](../../../../data/semantic_coverage/criminal-gene-edited-embryos.json).

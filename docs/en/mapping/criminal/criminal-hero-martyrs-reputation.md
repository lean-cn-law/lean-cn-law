## Criminal Law Art. 299-1: infringing the reputation or honor of heroes and martyrs

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 299-1: insulting, defaming or otherwise infringing the reputation or honor of heroes and martyrs, harming public interest, in serious circumstances: up to three years, criminal detention, public surveillance or deprivation of political rights.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.HeroMartyrsReputationCrime` · namespace `CnLaw.Semantics.CriminalHeroMartyrsReputation`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 299-1 (elements) | Insults, defames or otherwise infringes the reputation or honor of heroes and martyrs ∧ harms public interest ∧ serious circumstances → elements established. | `art299_1_elements_iff`, `art299_1_elements_negated_iff`, `art299_1_elements_edges` |
| Article 299-1 fixed-term bounds | Up to three years = 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention, public surveillance and deprivation of political rights not modeled. | `art299_1_fixed_term_bounds_iff`, `art299_1_fixed_term_bounds_negated_iff`, `art299_1_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “insulting, defaming or otherwise infringing the reputation or honor of heroes and martyrs”, “heroes and martyrs”, “harming public interest” and “serious circumstances”; sentencing discretion; criminal detention, public surveillance and deprivation of political rights — all determined by external norms or facts.

**Scope note.** The elements of Article 299-1 are a three-way conjunction; fixed-term months follow Articles 45 and 99 (6–36). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HeroMartyrsReputationCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.HeroMartyrsReputationCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第299条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-hero-martyrs-reputation.json`](../../../../data/semantic_coverage/criminal-hero-martyrs-reputation.json).

## Criminal Law Art. 445: refusing to rescue wounded or sick soldiers in wartime

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 445: in wartime, while holding a medical treatment post, having conditions to treat but refusing to treat seriously wounded or sick soldiers: up to five years or criminal detention; causing serious disability, death or other serious circumstances: five to ten years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.WartimeRefusalToRescueSoldiersCrime` · namespace `CnLaw.Semantics.CriminalWartimeRefusalToRescueSoldiers`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 445 (elements) | In wartime on a medical treatment post ∧ has conditions to treat ∧ refuses to treat seriously wounded or sick soldiers → elements established. | `art445_elements_iff`, `art445_elements_negated_iff`, `art445_elements_edges` |
| Article 445 (two penalty tiers) | Elements established ∧ no serious disability or death → basic tier (up to five years or criminal detention); elements established ∧ serious disability, death or other serious circumstances → aggravated tier (five to ten years); the tiers are exclusive. | `art445_penalty_tiers_iff`, `art445_penalty_tiers_negated_iff`, `art445_penalty_tiers_exclusive`, `art445_penalty_tiers_edges` |
| Article 445 basic fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art445_basic_fixed_term_bounds_iff`, `art445_basic_fixed_term_bounds_negated_iff`, `art445_basic_fixed_term_bounds_edges` |
| Article 445 aggravated fixed-term bounds | Five to ten years is 60 to 120 months (Article 99 inclusive). | `art445_aggravated_fixed_term_bounds_iff`, `art445_aggravated_fixed_term_bounds_negated_iff`, `art445_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “wartime”, “medical treatment post”, “conditions to treat”, “seriously wounded or sick soldiers”, “serious disability or death” and “other serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 445 are a three-way conjunction; the penalty has a basic and an aggravated tier (mutually exclusive); fixed-term months follow Articles 45 and 99 (6–60, 60–120). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeRefusalToRescueSoldiersCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeRefusalToRescueSoldiersCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第445条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-wartime-refusal-to-rescue-soldiers.json`](../../../../data/semantic_coverage/criminal-wartime-refusal-to-rescue-soldiers.json).

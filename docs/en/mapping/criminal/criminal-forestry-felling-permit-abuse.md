## Criminal Law Art. 407: illegally issuing forestry felling permits

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 407: forestry authority personnel who, in violation of the Forestry Law, issue forestry felling permits beyond the approved annual felling quota or abuse the issuance of forestry felling permits in violation of regulations, if the circumstances are serious and forests are seriously damaged: up to three years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ForestryFellingPermitAbuseCrime` · namespace `CnLaw.Semantics.CriminalForestryFellingPermitAbuse`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 407 (elements) | Forestry authority personnel violate the Forestry Law ∧ (issue permits beyond the approved annual felling quota ∨ abuse the issuance of forestry felling permits) ∧ serious circumstances ∧ serious damage to forests → elements established. | `art407_elements_iff`, `art407_elements_negated_iff`, `art407_elements_edges` |
| Article 407 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art407_fixed_term_bounds_iff`, `art407_fixed_term_bounds_negated_iff`, `art407_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “forestry authority personnel”, “violation of the Forestry Law”, “approved annual felling quota”, “abuse of permit issuance”, “serious circumstances” and “serious damage to forests”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 407 are “forestry authority personnel violate the Forestry Law ∧ (over-quota issuance ∨ abusive issuance) ∧ serious circumstances ∧ serious damage to forests”; the sanction is up to three years or criminal detention; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForestryFellingPermitAbuseCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ForestryFellingPermitAbuseCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第407条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-forestry-felling-permit-abuse.json`](../../../../data/semantic_coverage/criminal-forestry-felling-permit-abuse.json).

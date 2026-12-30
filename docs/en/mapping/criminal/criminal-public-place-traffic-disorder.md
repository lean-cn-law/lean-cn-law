## Criminal Law Art. 291: gathering a crowd to disturb public place order or traffic order

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 291. The model treats gathering a crowd to disturb order in a public place (such as a station, wharf, civil airport, shopping mall, park, theatre, exhibition hall or sports ground) and gathering a crowd to block traffic or disrupt traffic order as alternatives. It also requires resistance or obstruction directed at public order officers lawfully performing their duties and serious circumstances. Ringleaders face up to five years of fixed-term imprisonment, criminal detention or public surveillance. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PublicPlaceTrafficDisorderCrime` · namespace `CnLaw.Semantics.CriminalPublicPlaceTrafficDisorder`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 291 (elements) | (Gathers a crowd to disturb order in a public place ∨ gathers a crowd to block traffic or disrupt traffic order) ∧ resists or obstructs public order officers in the lawful performance of their duties ∧ serious circumstances → elements established. | `art291_elements_iff`, `art291_elements_negated_iff`, `art291_elements_edges` |
| Article 291 (punishable subject) | Elements established ∧ is a ringleader → punishable under this article; not punishable under this article when elements fail or the person is not a ringleader. | `art291_principal_only_iff`, `art291_principal_only_negated_iff`, `art291_principal_only_edges` |
| Article 291 fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here. | `art291_fixed_term_bounds_iff`, `art291_fixed_term_bounds_negated_iff`, `art291_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “public place order”, “blocking traffic or disrupting traffic order”, “public order officers”, “lawful performance of duties”, “serious circumstances” and “ringleaders”; surrender, meritorious service, combined punishment; sentencing discretion; and whether non-ringleaders are evaluated under other norms — all determined by external norms or facts.

**Scope note.** Article 291 punishes only ringleaders. The model accepts either or both forms of crowd activity and requires both obstruction or resistance to the lawful performance of duties and serious circumstances. Fixed-term months follow Articles 45 and 99 (6–60). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicPlaceTrafficDisorderCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (see CI for the commit); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicPlaceTrafficDisorderCrime.lean --check-downstream` (35 candidates generated, 24 sampled locally under the default cap, all 24 valid and killed). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第291条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-public-place-traffic-disorder.json`](../../../../data/semantic_coverage/criminal-public-place-traffic-disorder.json).

## Criminal Law Art. 360: spreading venereal diseases

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 360: knowingly suffering from syphilis, gonorrhoea or other serious venereal diseases and engaging in prostitution or soliciting prostitution: up to five years, criminal detention or public surveillance, and a fine. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.VenerealDiseaseProstitutionCrime` · namespace `CnLaw.Semantics.CriminalVenerealDiseaseProstitution`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 360 (elements) | Knowingly suffers from syphilis, gonorrhoea or other serious venereal diseases ∧ (engages in prostitution ∨ solicits prostitution) → elements established. | `art360_elements_iff`, `art360_elements_negated_iff`, `art360_elements_edges` |
| Article 360 fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention, public surveillance and fines not modeled here. | `art360_fixed_term_bounds_iff`, `art360_fixed_term_bounds_negated_iff`, `art360_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “syphilis, gonorrhoea or other serious venereal diseases”, “knowingly”, “prostitution” and “soliciting prostitution”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention, public surveillance and fines — all determined by external norms or facts.

**Scope note.** The elements of Article 360 are “knowingly suffering from a serious venereal disease ∧ (prostitution ∨ soliciting prostitution)”; the sanction is up to five years, criminal detention or public surveillance, and a fine; fixed-term months follow Articles 45 and 99 (6–60). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.VenerealDiseaseProstitutionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/VenerealDiseaseProstitutionCrime.lean --check-downstream` (23 candidates: 23 valid, 0 invalid; killed 23/23, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第360条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-venereal-disease-prostitution.json`](../../../../data/semantic_coverage/criminal-venereal-disease-prostitution.json).

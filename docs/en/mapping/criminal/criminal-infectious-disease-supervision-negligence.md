## Criminal Law Art. 409: dereliction of duty in infectious disease prevention and control

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 409: personnel of the government health administration departments engaged in infectious disease prevention and control who are grossly negligent, causing the spread or epidemic of infectious diseases, if the circumstances are serious: up to three years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.InfectiousDiseaseSupervisionNegligenceCrime` · namespace `CnLaw.Semantics.CriminalInfectiousDiseaseSupervisionNegligence`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 409 (elements) | Government health administration personnel engaged in infectious disease prevention and control are grossly negligent ∧ (causes infectious disease spread ∨ epidemic) ∧ serious circumstances → elements established. | `art409_elements_iff`, `art409_elements_negated_iff`, `art409_elements_edges` |
| Article 409 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art409_fixed_term_bounds_iff`, `art409_fixed_term_bounds_negated_iff`, `art409_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “personnel of the government health administration departments engaged in infectious disease prevention and control”, “gross negligence”, “spread or epidemic of infectious diseases” and “serious circumstances”; surrender, meritorious service, combined punishment; sentencing discretion; and the specific application of criminal detention — all determined by external norms or facts.

**Scope note.** The elements of Article 409 are “health administration personnel engaged in infectious disease prevention and control are grossly negligent ∧ (causes spread ∨ epidemic) ∧ serious circumstances”; the sanction is up to three years or criminal detention; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InfectiousDiseaseSupervisionNegligenceCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseSupervisionNegligenceCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第409条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-infectious-disease-supervision-negligence.json`](../../../../data/semantic_coverage/criminal-infectious-disease-supervision-negligence.json).

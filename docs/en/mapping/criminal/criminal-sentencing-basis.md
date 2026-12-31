## Criminal Law Art. 61: basis for sentencing

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 61: when deciding the penalty for an offender, the court shall base its decision on the facts of the crime, the nature of the crime, the circumstances and the degree of harm to society, and sentence in accordance with the relevant provisions of this Law.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBasisCrime` · namespace `CnLaw.Semantics.CriminalSentencingBasis`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 61 (basis for sentencing) | Based on facts of crime ∧ nature of crime ∧ circumstances ∧ degree of social harm → Article 61 requirement satisfied. | `art61_sentencing_basis_iff`, `art61_sentencing_basis_negated_iff`, `art61_sentencing_basis_edges` |

**Outside this module.** The assessment of “facts of the crime”, “nature of the crime”, “circumstances” and “degree of harm to society”; the specific application of “relevant provisions of this Law” — all determined by external norms or facts.

**Scope note.** The basis for sentencing in Article 61 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBasisCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SentencingBasisCrime.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第061条.md`; national coverage entries are in [`data/semantic_coverage/criminal-sentencing-basis.json`](../../../../data/semantic_coverage/criminal-sentencing-basis.json).

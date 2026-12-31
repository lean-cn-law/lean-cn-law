## Criminal Law Art. 85: expiry of the parole period

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 85: for an offender on parole, community correction shall be implemented according to law during the parole period; if there is no circumstance provided in Article 86 of this Law, upon expiry of the parole period, the original sentence shall be deemed completely executed and shall be publicly announced.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ParoleCompletionCrime` · namespace `CnLaw.Semantics.CriminalParoleCompletion`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 85 (expiry of parole period) | Parole period expires ∧ no Article 86 circumstance → original sentence deemed completely executed. | `art85_parole_completion_iff`, `art85_parole_completion_negated_iff`, `art85_parole_completion_edges` |

**Outside this module.** The assessment of “parole period expires” and “Article 86 circumstance”; content and implementation of community correction; public announcement procedure; Article 86 parole revocation (separate module) — all determined by external norms or facts.

**Scope note.** The legal-consequence requirement of Article 85 is “parole period expires ∧ no Article 86 circumstance” (two-way conjunction). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ParoleCompletionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ParoleCompletionCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第085条.md`; national coverage entries are in [`data/semantic_coverage/criminal-parole-completion.json`](../../../../data/semantic_coverage/criminal-parole-completion.json).

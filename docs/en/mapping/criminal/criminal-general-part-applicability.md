## Criminal Law Art. 101: application of the General Part to other laws with penal provisions

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 101: the General Part of this Law applies to other laws that contain penal provisions, except where those other laws have special provisions.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.GeneralPartApplicabilityCrime` · namespace `CnLaw.Semantics.CriminalGeneralPartApplicability`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 101 (General Part vs special provisions tiers) | Other law with penal provisions ∧ no special provision → General Part applies; other law with penal provisions ∧ special provision → special provision applies; the tiers are exclusive. | `art101_applicability_tiers_iff`, `art101_applicability_tiers_negated_iff`, `art101_applicability_tiers_exclusive`, `art101_applicability_tiers_edges` |

**Outside this module.** The assessment of “other law with penal provisions” and “special provisions”; validity and conflict resolution of penal provisions in other laws — all determined by external norms or facts.

**Scope note.** The two tiers — “General Part applies” and “special provision of other law applies” — are divided by whether the other law has special provisions (mutually exclusive). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GeneralPartApplicabilityCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GeneralPartApplicabilityCrime.lean --check-downstream` (13 candidates: 13 valid, 0 invalid; killed 13/13, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第101条.md`; national coverage entries are in [`data/semantic_coverage/criminal-general-part-applicability.json`](../../../../data/semantic_coverage/criminal-general-part-applicability.json).

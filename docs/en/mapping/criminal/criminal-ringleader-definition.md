## Criminal Law Art. 97: definition of ringleader

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 97: “ringleader” as used in this Law means an offender who plays an organizing, planning or directing role in a criminal group or a mass crime.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.RingleaderDefinitionCrime` · namespace `CnLaw.Semantics.CriminalRingleaderDefinition`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 97 (ringleader) | In a criminal group or mass crime ∧ plays an organizing, planning or directing role → ringleader. | `art97_ringleader_iff`, `art97_ringleader_negated_iff`, `art97_ringleader_edges` |

**Outside this module.** The assessment of “criminal group or mass crime” and “organizing, planning or directing role”; Article 26 criminal group provisions; the application of Article 97 in specific chapter provisions — all determined by external norms or facts.

**Scope note.** Article 97 ringleader is a two-way conjunction (the second aggregates the three roles listed in the statute). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RingleaderDefinitionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RingleaderDefinitionCrime.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第097条.md`; national coverage entries are in [`data/semantic_coverage/criminal-ringleader-definition.json`](../../../../data/semantic_coverage/criminal-ringleader-definition.json).

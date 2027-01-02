## Criminal Law Art. 94: scope of judicial personnel

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 94: “judicial personnel” as used in this Law means personnel with the duties of investigation, prosecution, adjudication or supervision.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.JudicialPersonnelDefinitionCrime` · namespace `CnLaw.Semantics.CriminalJudicialPersonnelDefinition`. Distinct from the existing general-part modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 94 (judicial personnel scope) | Has investigation, prosecution, adjudication or supervision duties → judicial personnel. | `art94_judicial_personnel_iff`, `art94_judicial_personnel_negated_iff`, `art94_judicial_personnel_edges` |

**Outside this module.** The assessment of “duties of investigation”, “duties of prosecution”, “duties of adjudication” and “duties of supervision”; factual determinations of identity and duties; the Article 93 scope of State functionaries — all determined by external norms or facts.

**Scope note.** Article 94 judicial personnel is a four-way alternative (or). The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.JudicialPersonnelDefinitionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/JudicialPersonnelDefinitionCrime.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第094条.md`; national coverage entries are in [`data/semantic_coverage/criminal-judicial-personnel-definition.json`](../../../../data/semantic_coverage/criminal-judicial-personnel-definition.json).

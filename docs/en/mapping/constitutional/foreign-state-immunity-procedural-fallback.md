## Foreign State Immunity Law Art. 16: supplementary application of procedural law

The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01), Article 16: for trial and enforcement proceedings in civil cases concerning foreign states and their property, where this Law has no provision, the provisions of the civil procedure law of the PRC and other relevant laws apply.

Module `CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback`, namespace `CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback`. Distinct from the existing `Immunity` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 16 (supplementary application) | Trial/enforcement proceedings ∧ this Law has no provision ∧ PRC civil procedure law and other laws apply → Article 16 satisfied. | `art16_procedural_fallback_iff`, `art16_procedural_fallback_negated_iff`, `art16_procedural_fallback_edges` |

**Outside this module.** The assessment of proceedings, absence of provision and supplementary application — all determined by external norms or facts.

**Scope note.** Article 16 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ProceduralFallback.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_052/articles/第016条.md`; national coverage entries are in [`data/semantic_coverage/foreign-state-immunity-procedural-fallback.json`](../../../../data/semantic_coverage/foreign-state-immunity-procedural-fallback.json).

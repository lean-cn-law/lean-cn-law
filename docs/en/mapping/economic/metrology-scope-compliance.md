## Metrology Law Art. 2: scope of application and duty of compliance

The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26), Article 2: within the territory of the PRC, establishing metrology benchmark instruments or metrology standard instruments, conducting metrology verification, and manufacturing, repairing, selling or using measuring instruments must comply with this Law.

Module `CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance`, namespace `CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance`. Distinct from the existing `Metrology` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 2 (scope) | Within territory ∧ benchmark instruments ∧ standard instruments ∧ verification ∧ manufacture/repair/sale/use ∧ comply with Law → Article 2 satisfied. | `art2_application_scope_compliance_iff`, `art2_application_scope_compliance_negated_iff`, `art2_application_scope_compliance_edges` |

**Outside this module.** The assessment of territory, metrology activities and the duty of compliance — all determined by external norms or facts.

**Scope note.** Article 2 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.ApplicationScopeAndCompliance.lean --check-downstream` (22 candidates: 22 valid, 0 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_005/articles/第002条.md`; national coverage entries are in [`data/semantic_coverage/metrology-scope-compliance.json`](../../../../data/semantic_coverage/metrology-scope-compliance.json).

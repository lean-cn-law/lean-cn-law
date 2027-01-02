## Metrology Law Art. 33: formulation and approval of implementation rules

The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26), Article 33: the State Council metrology administrative department formulates implementation rules in accordance with this Law and submits them to the State Council for approval and implementation.

Module `CnLaw.Semantics.Economic.Metrology.ImplementationRules`, namespace `CnLaw.Semantics.Economic.Metrology.ImplementationRules`. Distinct from the existing `Metrology` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 33 (implementation rules) | State Council metrology department ∧ formulates rules per Law ∧ submitted to State Council for approval/implementation → Article 33 satisfied. | `art33_implementation_rules_iff`, `art33_implementation_rules_negated_iff`, `art33_implementation_rules_edges` |

**Outside this module.** The assessment of formulating body, formulation per Law and approval procedure — all determined by external norms or facts.

**Scope note.** Article 33 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.Metrology.ImplementationRules`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.ImplementationRules.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_005/articles/第033条.md`; national coverage entries are in [`data/semantic_coverage/metrology-implementation-rules.json`](../../../../data/semantic_coverage/metrology-implementation-rules.json).

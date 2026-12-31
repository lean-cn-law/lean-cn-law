## Foreign State Immunity Law Art. 17: methods of serving process on a foreign state

The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01), Article 17: PRC courts serving a summons or other litigation documents on a foreign state shall do so by: (1) methods provided by an international treaty to which the foreign state and the PRC are parties or which both have participated in; (2) other methods accepted by the foreign state and not prohibited by PRC law.

Module `CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods`, namespace `CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods`. Distinct from the existing `Immunity` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 17 (service methods) | Treaty method ∨ other method accepted and not prohibited → Article 17 satisfied. | `art17_service_methods_iff`, `art17_service_methods_negated_iff`, `art17_service_methods_edges` |

**Outside this module.** The assessment of each service method — all determined by external norms or facts.

**Scope note.** Article 17 is a two-way disjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_052/articles/第017条.md`; national coverage entries are in [`data/semantic_coverage/foreign-state-immunity-service-methods.json`](../../../../data/semantic_coverage/foreign-state-immunity-service-methods.json).

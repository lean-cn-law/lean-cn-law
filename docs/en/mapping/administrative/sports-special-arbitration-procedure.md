## Sports Law Art. 100: special sports arbitration procedure

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 100: sports event disputes requiring immediate handling apply the special sports arbitration procedure; the special procedure is prescribed by the sports arbitration rules.

Module `CnLaw.Semantics.Administrative.Sports.SpecialArbitrationProcedure`, namespace `CnLaw.Semantics.Administrative.Sports.SpecialArbitrationProcedure`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 100(1) | Sports event disputes requiring immediate handling apply special arbitration procedure → Article 100 satisfied. | `art100_special_arbitration_procedure_iff`, `art100_special_arbitration_procedure_negated_iff`, `art100_special_arbitration_procedure_edges` |
| Article 100(2) (supporting) | Special procedure is prescribed by sports arbitration rules; article and paragraph pinned by theorem. | `art100_special_arbitration_procedure_iff`, `art100_supporting_provision` |

**Outside this module.** The assessment of disputes requiring immediate handling and the special procedure — all determined by external norms or facts.

**Scope note.** Article 100 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SpecialArbitrationProcedure`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SpecialArbitrationProcedure.lean --check-downstream` (8 candidates: 8 valid, 0 invalid; killed 8/8, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第100条.md`; national coverage entries are in [`data/semantic_coverage/sports-special-arbitration-procedure.json`](../../../../data/semantic_coverage/sports-special-arbitration-procedure.json).

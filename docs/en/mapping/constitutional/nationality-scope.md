## Nationality Law Art. 1: scope of application

The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10), Article 1: the acquisition, loss and restoration of PRC nationality are all governed by this Law.

Module `CnLaw.Semantics.Constitutional.PublicOffice.NationalityScope`, namespace `CnLaw.Semantics.Constitutional.PublicOffice.NationalityScope`. Distinct from the existing `Nationality` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1 (scope) | Acquisition governed by Law ∧ loss governed by Law ∧ restoration governed by Law → Article 1 satisfied. | `art1_nationality_scope_iff`, `art1_nationality_scope_negated_iff`, `art1_nationality_scope_edges` |

**Outside this module.** The assessment of acquisition, loss and restoration of nationality — all determined by external norms or facts.

**Scope note.** Article 1 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityScope`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityScope.lean --check-downstream` (9 candidates: 9 valid, 0 invalid; killed 9/9, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_005/articles/第001条.md`; national coverage entries are in [`data/semantic_coverage/nationality-scope.json`](../../../../data/semantic_coverage/nationality-scope.json).

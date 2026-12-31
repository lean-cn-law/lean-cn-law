## Nationality Law Art. 2: unified multi-ethnic state and nationality of all ethnic groups

The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10), Article 2: the PRC is a unified multi-ethnic state, and all people of all ethnic groups have PRC nationality.

Module `CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple`, namespace `CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple`. Distinct from the existing `Nationality` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 2 (multi-ethnic principle) | PRC is a unified multi-ethnic state ∧ all people of all ethnic groups have PRC nationality → Article 2 satisfied. | `art2_multiethnic_principle_iff`, `art2_multiethnic_principle_negated_iff`, `art2_multiethnic_principle_edges` |

**Outside this module.** The assessment of state structure and nationality of all ethnic groups — all determined by external norms or facts.

**Scope note.** Article 2 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityMultiEthnicPrinciple.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_005/articles/第002条.md`; national coverage entries are in [`data/semantic_coverage/nationality-multiethnic-principle.json`](../../../../data/semantic_coverage/nationality-multiethnic-principle.json).

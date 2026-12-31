## Nationality Law Art. 3: non-recognition of dual nationality

The Nationality Law of the PRC (`cn_02_005`, promulgated and effective 1980-09-10), Article 3: the PRC does not recognize dual nationality of Chinese citizens.

Module `CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality`, namespace `CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality`. Distinct from the existing `Nationality` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 3 (no dual nationality) | Chinese citizen ∧ PRC does not recognize dual nationality of Chinese citizens → Article 3 satisfied. | `art3_no_dual_nationality_iff`, `art3_no_dual_nationality_negated_iff`, `art3_no_dual_nationality_edges` |

**Outside this module.** The assessment of Chinese citizen status and dual nationality — all determined by external norms or facts.

**Scope note.** Article 3 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.PublicOffice.NationalityNoDualNationality.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_005/articles/第003条.md`; national coverage entries are in [`data/semantic_coverage/nationality-no-dual-nationality.json`](../../../../data/semantic_coverage/nationality-no-dual-nationality.json).

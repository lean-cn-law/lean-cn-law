## Sports Law Art. 40: professional sports development

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 40: the State promotes and regulates the market-oriented and professional development of professional sports, and improves the capability and competitive level of professional sports events.

Module `CnLaw.Semantics.Administrative.Sports.ProfessionalSports`, namespace `CnLaw.Semantics.Administrative.Sports.ProfessionalSports`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 40 (professional sports development) | State promotes and regulates marketization and professionalization ∧ improves event capability and competitive level → Article 40 satisfied. | `art40_professional_sports_iff`, `art40_professional_sports_negated_iff`, `art40_professional_sports_edges` |

**Outside this module.** The assessment of marketization, professionalization, event capability and competitive level — all determined by external norms or facts.

**Scope note.** Article 40 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.ProfessionalSports`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ProfessionalSports.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第040条.md`; national coverage entries are in [`data/semantic_coverage/sports-professional-sports.json`](../../../../data/semantic_coverage/sports-professional-sports.json).

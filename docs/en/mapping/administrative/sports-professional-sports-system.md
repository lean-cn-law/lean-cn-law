## Sports Law Art. 72: professional sports development system and club governance

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 72: the State improves the professional sports development system, expands development channels, supports the professionalization of athletes and coaches, and improves the maturity and standardization of professional sports; professional sports clubs shall improve internal governance mechanisms, improve corporate governance structures, and give full play to their role as market entities.

Module `CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem`, namespace `CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 72(1) | Improve development system ∧ expand channels ∧ support professionalization of athletes/coaches ∧ improve maturity/standardization → Article 72 satisfied. | `art72_professional_sports_system_iff`, `art72_professional_sports_system_negated_iff`, `art72_professional_sports_system_edges` |
| Article 72(2) (supporting) | Clubs improve internal governance ∧ improve corporate governance ∧ give full play to market entity role; article and paragraph pinned by theorem. | `art72_professional_sports_system_iff`, `art72_supporting_provision` |

**Outside this module.** The assessment of development system, channels, professionalization, maturity/standardization and club governance — all determined by external norms or facts.

**Scope note.** Article 72 is a seven-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ProfessionalSportsSystem.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第072条.md`; national coverage entries are in [`data/semantic_coverage/sports-professional-sports-system.json`](../../../../data/semantic_coverage/sports-professional-sports-system.json).

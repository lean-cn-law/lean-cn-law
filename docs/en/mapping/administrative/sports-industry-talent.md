## Sports Law Art. 75: professional talent cultivation for the sports industry

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 75: the State encourages qualified higher education institutions to establish sports industry-related majors, carry out university-enterprise cooperation, strengthen vocational education and training, cultivate sports industry professionals, and form a talent team that effectively supports sports industry development.

Module `CnLaw.Semantics.Administrative.Sports.SportsIndustryTalent`, namespace `CnLaw.Semantics.Administrative.Sports.SportsIndustryTalent`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 75 (industry talent cultivation) | Encourage qualified universities to offer majors ∧ university-enterprise cooperation ∧ strengthen vocational education/training ∧ cultivate professionals ∧ form talent team supporting development → Article 75 satisfied. | `art75_sports_industry_talent_iff`, `art75_sports_industry_talent_negated_iff`, `art75_sports_industry_talent_edges` |

**Outside this module.** The assessment of major establishment, university-enterprise cooperation, vocational training, talent cultivation and talent team — all determined by external norms or facts.

**Scope note.** Article 75 is a five-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsIndustryTalent`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsIndustryTalent.lean --check-downstream` (18 candidates: 18 valid, 0 invalid; killed 18/18, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第075条.md`; national coverage entries are in [`data/semantic_coverage/sports-industry-talent.json`](../../../../data/semantic_coverage/sports-industry-talent.json).

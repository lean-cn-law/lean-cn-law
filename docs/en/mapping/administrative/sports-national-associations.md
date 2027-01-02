## Sports Law Art. 65: national single-sport associations

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 65: national single-sport associations are lawfully registered sports social organizations that represent China in corresponding international single-sport organizations and, in accordance with their charters, join the All-China Sports Federation and send representatives as members of the Chinese Olympic Committee; they are responsible for the popularization and improvement of their sports, formulate technical specifications, competition rules and group standards, and regulate sports event activities.

Module `CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations`, namespace `CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 65(1) | Lawfully registered sports social organization ∧ represent China in international single-sport organizations ∧ join federation/COC per charter → Article 65 satisfied. | `art65_national_sports_associations_iff`, `art65_national_sports_associations_negated_iff`, `art65_national_sports_associations_edges` |
| Article 65(2) (supporting) | Responsible for popularization/improvement ∧ formulate technical specs, competition rules, group standards ∧ regulate event activities; article and paragraph pinned by theorem. | `art65_national_sports_associations_iff`, `art65_supporting_provision` |

**Outside this module.** The assessment of registration, international representation, charter-based membership, popularization/improvement and standards — all determined by external norms or facts.

**Scope note.** Article 65 is a six-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第065条.md`; national coverage entries are in [`data/semantic_coverage/sports-national-associations.json`](../../../../data/semantic_coverage/sports-national-associations.json).

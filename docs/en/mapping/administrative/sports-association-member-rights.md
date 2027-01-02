## Sports Law Art. 66: single-sport associations safeguarding members' rights

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 66: single-sport associations shall safeguard the lawful rights and interests of their members according to law, and actively reflect members' opinions and suggestions to relevant units.

Module `CnLaw.Semantics.Administrative.Sports.AssociationMemberRights`, namespace `CnLaw.Semantics.Administrative.Sports.AssociationMemberRights`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 66 (member rights) | Associations safeguard members' lawful rights/interests ∧ actively reflect opinions/suggestions to relevant units → Article 66 satisfied. | `art66_association_member_rights_iff`, `art66_association_member_rights_negated_iff`, `art66_association_member_rights_edges` |

**Outside this module.** The assessment of members' lawful rights and reflection of opinions — all determined by external norms or facts.

**Scope note.** Article 66 is a two-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.AssociationMemberRights`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.AssociationMemberRights.lean --check-downstream` (6 candidates: 6 valid, 0 invalid; killed 6/6, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第066条.md`; national coverage entries are in [`data/semantic_coverage/sports-association-member-rights.json`](../../../../data/semantic_coverage/sports-association-member-rights.json).

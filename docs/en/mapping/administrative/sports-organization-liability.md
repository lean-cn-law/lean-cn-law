## Sports Law Art. 110: liability of sports organizations

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 110: where a sports organization violates this Law, relevant departments order correction, give a warning and impose sanctions according to law on responsible leaders and directly responsible personnel; the organization may also be ordered to suspend activities for a limited period and may be ordered to replace the directly responsible person in charge; in serious circumstances, its registration shall be revoked.

Module `CnLaw.Semantics.Administrative.Sports.SportsOrganizationLiability`, namespace `CnLaw.Semantics.Administrative.Sports.SportsOrganizationLiability`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 110 (mandatory sanctions) | Organization violates Law ∧ relevant department orders correction ∧ warning given ∧ responsible personnel sanctioned according to law → Article 110 satisfied. | `art110_sports_organization_liability_iff`, `art110_sports_organization_liability_negated_iff`, `art110_sports_organization_liability_edges` |

**Outside this module.** Discretionary suspension/replacement and revocation of registration in serious circumstances are left to external norms or facts for assessment.

**Scope note.** The mandatory core of Article 110 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.SportsOrganizationLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.SportsOrganizationLiability.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第110条.md`; national coverage entries are in [`data/semantic_coverage/sports-organization-liability.json`](../../../../data/semantic_coverage/sports-organization-liability.json).

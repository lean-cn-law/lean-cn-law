## Sports Law Art. 119: civil, public security and criminal liability

The Sports Law of the PRC (`cn_04_025`, revised 2022-06-24, effective 2023-01-01), Article 119: violation of this Law causing property loss or other damage gives rise to civil liability according to law; conduct constituting a violation of public security administration is punished by a public security penalty according to law; conduct constituting a crime is subject to criminal liability according to law.

Module `CnLaw.Semantics.Administrative.Sports.LegalLiability`, namespace `CnLaw.Semantics.Administrative.Sports.LegalLiability`. Distinct from the existing `Sports` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 119 (civil branch) | Violates Law causing property loss/other damage ∧ bears civil liability per law → branch satisfied. | `art119_civil_liability_iff`, `art119_civil_liability_negated_iff`, `art119_civil_liability_edges` |
| Article 119 (public security branch) | Constitutes public security violation ∧ public security penalty by organ per law → branch satisfied. | `art119_public_security_liability_iff`, `art119_public_security_liability_negated_iff`, `art119_public_security_liability_edges` |
| Article 119 (criminal branch) | Constitutes crime ∧ criminal liability pursued per law → branch satisfied. | `art119_criminal_liability_iff`, `art119_criminal_liability_negated_iff`, `art119_criminal_liability_edges` |

**Outside this module.** The assessment of violations, damage, public security violations and crimes — all determined by external norms or facts.

**Scope note.** Article 119 is verified as three independent liability branches, not a conjunction requiring all three. Each branch model carries `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Administrative.Sports.LegalLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.LegalLiability.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第119条.md`; national coverage entries are in [`data/semantic_coverage/sports-legal-liability.json`](../../../../data/semantic_coverage/sports-legal-liability.json).

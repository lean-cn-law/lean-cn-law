## Metrology Law Art. 11: principles for metrology verification

The Metrology Law of the PRC (`cn_05_005`, fifth amendment effective 2018-10-26), Article 11: metrology verification work shall be conducted in accordance with the principle of economic rationality and carried out on site and nearby.

Module `CnLaw.Semantics.Economic.Metrology.VerificationPrinciples`, namespace `CnLaw.Semantics.Economic.Metrology.VerificationPrinciples`. Distinct from the existing `Metrology` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 11 (verification principles) | Metrology verification work ∧ economic rationality principle ∧ on site and nearby → Article 11 satisfied. | `art11_verification_principles_iff`, `art11_verification_principles_negated_iff`, `art11_verification_principles_edges` |

**Outside this module.** The assessment of verification work, economic rationality and on-site/nearby conduct — all determined by external norms or facts.

**Scope note.** Article 11 is a three-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Economic.Metrology.VerificationPrinciples`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.VerificationPrinciples.lean --check-downstream` (10 candidates: 10 valid, 0 invalid; killed 10/10, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_05_005/articles/第011条.md`; national coverage entries are in [`data/semantic_coverage/metrology-verification-principles.json`](../../../../data/semantic_coverage/metrology-verification-principles.json).

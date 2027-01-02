## Foreign State Immunity Law Art. 19: certificates and opinions of the Ministry of Foreign Affairs

The Foreign State Immunity Law of the PRC (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01), Article 19: certificates issued by the Ministry of Foreign Affairs of the PRC on factual questions concerning state acts listed in Article 19(1)(1)–(3) shall be admitted by PRC courts; for other matters outside the preceding paragraph involving diplomatic affairs or other major national interests, the Ministry may issue opinions to PRC courts.

Module `CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements`, namespace `CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements`. Distinct from the existing `Immunity` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 19(1) | MFA issues certificate on listed state-act fact questions ∧ PRC court shall admit → Article 19(1) satisfied. | `art19_mfa_certificate_iff`, `art19_mfa_certificate_negated_iff`, `art19_mfa_certificate_edges` |
| Article 19(2) | Other matters involving diplomatic affairs/major national interests ∧ MFA may issue opinion → Article 19(2) satisfied. | `art19_mfa_opinion_iff`, `art19_mfa_opinion_negated_iff`, `art19_mfa_opinion_edges` |

**Outside this module.** The assessment of MFA certificates, admission duty, major national interest matters and opinions — all determined by external norms or facts.

**Scope note.** Article 19 is verified in two paragraphs, each a two-way conjunction. Both models carry `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Constitutional.Immunity.ForeignMinistryStatements.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_02_052/articles/第019条.md`; national coverage entries are in [`data/semantic_coverage/foreign-state-immunity-mfa-statements.json`](../../../../data/semantic_coverage/foreign-state-immunity-mfa-statements.json).

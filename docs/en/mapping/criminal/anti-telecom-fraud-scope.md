## Anti-Telecom Fraud Law Art. 3: territorial and personal scope

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 3: this Law applies to combating telecom network fraud committed within the PRC territory or abroad by PRC citizens. Foreign organizations or individuals that target the PRC territory or provide products, services or other assistance to others targeting the PRC territory shall be handled and held liable under this Law.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope`, namespace `CnLaw.Semantics.AntiTelecomFraud.Scope`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 3 para. 1 (scope) | Telecom fraud in PRC territory ∨ telecom fraud abroad by PRC citizens → this Law applies. | `art3_scope_iff`, `art3_scope_negated_iff`, `art3_scope_edges` |
| Article 3 para. 2 (foreign parties) | Foreign organization/individual ∧ targets PRC or provides products/services help → handled and held liable under this Law. | `art3_foreign_party_liability_iff`, `art3_foreign_party_liability_negated_iff`, `art3_foreign_party_liability_edges` |

**Outside this module.** The assessment of “within PRC territory”, “abroad by PRC citizens”, “foreign organization or individual” and “products, services or other assistance” — all determined by external norms or facts.

**Scope note.** Para. 1 of Article 3 is a two-way disjunction; para. 2 is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第003条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-scope.json`](../../../../data/semantic_coverage/anti-telecom-fraud-scope.json).

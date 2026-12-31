## Anti-Telecom Fraud Law Art. 1: legislative purpose

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 1: this Law is enacted in accordance with the Constitution to prevent, contain and punish telecom network fraud, strengthen anti-telecom fraud work, protect the lawful rights of citizens and organizations, and maintain social stability and national security.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.Purpose`, namespace `CnLaw.Semantics.AntiTelecomFraud.Purpose`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 1 (legislative purpose) | Prevents/contains/punishes fraud ∧ strengthens work ∧ protects rights ∧ maintains stability/security → Article 1 satisfied. | `art1_legislative_purpose_iff`, `art1_legislative_purpose_negated_iff`, `art1_legislative_purpose_edges` |

**Outside this module.** The specific content and measurement standards of the legislative purposes — all determined by external norms or facts.

**Scope note.** Article 1 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Purpose`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Purpose.lean --check-downstream` (13 candidates: 13 valid, 0 invalid; killed 13/13, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第001条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-purpose.json`](../../../../data/semantic_coverage/anti-telecom-fraud-purpose.json).

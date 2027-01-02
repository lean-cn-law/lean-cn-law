## Anti-Telecom Fraud Law Art. 2: definition of telecom network fraud

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 2: “telecom network fraud” means acts with the purpose of illegal possession, using telecom network technical means, through remote or non-contact means, defrauding public or private property.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.Definition`, namespace `CnLaw.Semantics.AntiTelecomFraud.Definition`. Distinct from the existing `AntiTelecomFraud/AccountOpening` and `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 2 (definition of telecom network fraud) | Illegal possession purpose ∧ telecom network technical means ∧ remote/non-contact means ∧ defrauds property → definition satisfied. | `art2_telecom_fraud_definition_iff`, `art2_telecom_fraud_definition_negated_iff`, `art2_telecom_fraud_definition_edges` |

**Outside this module.** The assessment of “illegal possession purpose”, “telecom network technical means”, “remote or non-contact means” and “defrauding property” — all determined by external norms or facts.

**Scope note.** Article 2 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Definition`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Definition.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第002条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-definition.json`](../../../../data/semantic_coverage/anti-telecom-fraud-definition.json).

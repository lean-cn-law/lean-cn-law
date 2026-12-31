## Anti-Telecom Fraud Law Art. 29: personal information protection, key protection and source verification

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 29: personal information processors shall, under the Personal Information Protection Law and other laws, standardize processing, strengthen protection, and establish prevention mechanisms against use in telecom fraud. Personal information protection departments and units shall implement key protection for logistics, transaction, loan, medical, matchmaking and other information possibly exploited by fraud. Public security handling fraud cases shall simultaneously verify the source of personal information used and pursue liability according to law.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.PersonalInfo`, namespace `CnLaw.Semantics.AntiTelecomFraud.PersonalInfo`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 29 para. 1 (processor obligations) | Personal info processor ∧ standardizes processing under PIPL etc. ∧ strengthens protection ∧ establishes prevention mechanism → para. 1 satisfied. | `art29_processor_obligations_iff`, `art29_processor_obligations_negated_iff`, `art29_processor_obligations_edges` |
| Article 29 para. 2 sentence 1 (key protection) | Personal info protection departments/units ∧ key protection of possibly exploited info → sentence satisfied. | `art29_key_protection_iff`, `art29_key_protection_negated_iff`, `art29_key_protection_edges` |
| Article 29 para. 2 sentence 2 (source verification and liability) | Public security handles fraud case ∧ verifies info source ∧ pursues liability according to law → sentence satisfied. | `art29_source_verification_iff`, `art29_source_verification_negated_iff`, `art29_source_verification_edges` |

**Outside this module.** The assessment of the listed concepts — all determined by external norms or facts.

**Scope note.** The three groups of rules in Article 29 are conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.PersonalInfo`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.PersonalInfo.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第029条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-personal-info.json`](../../../../data/semantic_coverage/anti-telecom-fraud-personal-info.json).

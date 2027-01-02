## Anti-Telecom Fraud Law Art. 26: evidence collection assistance, fraud clue transfer and feedback mechanism

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 26: where public security organs collect evidence in telecom fraud cases according to law, internet service providers shall timely provide technical support and assistance. When monitoring fraud information and activities, providers discovering fraud clues or risk information shall transfer them to public security, finance, telecom, cyberspace and other departments according to State regulations and the type and degree of risk. Relevant departments shall establish feedback mechanisms and timely inform transferring units.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.ClueTransfer`, namespace `CnLaw.Semantics.AntiTelecomFraud.ClueTransfer`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 26 para. 1 (evidence collection assistance) | Public security collects evidence in telecom fraud cases according to law ∧ internet provider timely provides technical support and assistance → para. 1 satisfied. | `art26_evidence_assistance_iff`, `art26_evidence_assistance_negated_iff`, `art26_evidence_assistance_edges` |
| Article 26 para. 2 sentence 1 (clue transfer) | Internet provider monitors fraud info/activities ∧ discovers clues/risk info ∧ transfers to public security/finance/telecom/cyberspace departments according to risk type and degree → sentence satisfied. | `art26_clue_transfer_iff`, `art26_clue_transfer_negated_iff`, `art26_clue_transfer_edges` |
| Article 26 para. 2 sentence 2 (feedback mechanism) | Relevant departments ∧ establish feedback mechanism ∧ timely inform transferring unit → sentence satisfied. | `art26_feedback_mechanism_iff`, `art26_feedback_mechanism_negated_iff`, `art26_feedback_mechanism_edges` |

**Outside this module.** The assessment of the listed concepts — all determined by external norms or facts.

**Scope note.** The three groups of rules in Article 26 are conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.ClueTransfer`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.ClueTransfer.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第026条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-clue-transfer.json`](../../../../data/semantic_coverage/anti-telecom-fraud-clue-transfer.json).

## Anti-Telecom Fraud Law Art. 11: re-verification of suspected abnormal phone card users and function restriction

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 11: telecom operators shall re-conduct real-name verification for suspected fraud abnormal phone card users identified through monitoring, and adopt differentiated verification measures according to risk levels. If verification is not conducted as required or fails, the operator may restrict or suspend card functions.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.Reverification`, namespace `CnLaw.Semantics.AntiTelecomFraud.Reverification`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 11 sentence 1 (re-verification) | Telecom operator ∧ suspected-fraud abnormal users ∧ re-conducts real-name verification ∧ differentiated measures by risk level → sentence satisfied. | `art11_real_name_reverification_iff`, `art11_real_name_reverification_negated_iff`, `art11_real_name_reverification_edges` |
| Article 11 sentence 2 (function restriction) | Not verified or failed verification ∧ restricts/suspends card functions → authority satisfied. | `art11_restrict_or_suspend_iff`, `art11_restrict_or_suspend_negated_iff`, `art11_restrict_or_suspend_edges` |

**Outside this module.** The assessment of “suspected fraud abnormal users”, “risk level”, “differentiated and corresponding measures” and “verification failed” — all determined by external norms or facts.

**Scope note.** Sentence 1 of Article 11 is a four-way conjunction; sentence 2 is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Reverification`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Reverification.lean --check-downstream` (20 candidates: 20 valid, 0 invalid; killed 20/20, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第011条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-reverification.json`](../../../../data/semantic_coverage/anti-telecom-fraud-reverification.json).

## Anti-Telecom Fraud Law Art. 20: fraud-related funds query, stop-payment, freezing, unfreezing and return system, and cooperation duty

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 20: the State Council public security department, with relevant departments, shall establish and improve systems for instant query, emergency stop-payment, fast freezing, timely unfreezing and return of fraud-related funds, and clarify conditions, procedures and remedies. Where the public security organ decides to take such measures according to law, banks and non-bank payment institutions shall cooperate.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.FundsFreeze`, namespace `CnLaw.Semantics.AntiTelecomFraud.FundsFreeze`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 20 para. 1 (funds measures system) | State Council public security with departments ∧ establishes instant query/emergency stop/fast freeze/timely unfreeze/return system ∧ clarifies conditions/procedures/remedies → para. 1 satisfied. | `art20_funds_measures_system_iff`, `art20_funds_measures_system_negated_iff`, `art20_funds_measures_system_edges` |
| Article 20 para. 2 (cooperation duty) | Public security decides measures according to law ∧ bank/non-bank payment institution cooperates → para. 2 satisfied. | `art20_cooperation_iff`, `art20_cooperation_negated_iff`, `art20_cooperation_edges` |

**Outside this module.** The assessment of the listed funds measures system, “conditions, procedures and remedies” and “decides according to law” — all determined by external norms or facts.

**Scope note.** Para. 1 of Article 20 is a three-way conjunction; para. 2 is a two-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.FundsFreeze`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.FundsFreeze.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第020条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-funds-freeze.json`](../../../../data/semantic_coverage/anti-telecom-fraud-funds-freeze.json).

## Anti-Telecom Fraud Law Art. 13: caller ID transmission, line rental and international gateway rules

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 13: telecom operators shall standardize real caller ID transmission and line rental, and block and trace modified-number calls. Operators shall strictly standardize caller ID transmission at international gateway offices, truthfully and accurately indicate the caller's country or region, and identify and block false or irregular caller IDs.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.CallerId`, namespace `CnLaw.Semantics.AntiTelecomFraud.CallerId`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 13 para. 1 (caller ID and line rules) | Telecom operator ∧ standardizes caller ID transmission and line rental ∧ blocks and traces modified-number calls → para. 1 satisfied. | `art13_caller_id_and_line_rules_iff`, `art13_caller_id_and_line_rules_negated_iff`, `art13_caller_id_and_line_rules_edges` |
| Article 13 para. 2 (international gateway) | Telecom operator ∧ strictly standardizes international gateway caller ID ∧ prompts country/region truthfully ∧ identifies and blocks false/irregular caller IDs → para. 2 satisfied. | `art13_international_gateway_iff`, `art13_international_gateway_negated_iff`, `art13_international_gateway_edges` |

**Outside this module.** The assessment of “real caller ID transmission”, “line rental”, “modified-number calls”, “international gateway offices” and “false or irregular caller IDs” — all determined by external norms or facts.

**Scope note.** Para. 1 of Article 13 is a three-way conjunction; para. 2 is a four-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.CallerId`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.CallerId.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第013条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-caller-id.json`](../../../../data/semantic_coverage/anti-telecom-fraud-caller-id.json).

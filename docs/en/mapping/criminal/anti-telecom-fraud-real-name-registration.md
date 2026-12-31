## Anti-Telecom Fraud Law Art. 9: real-name registration of telephone users and agent management

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 9: telecom business operators shall comprehensively implement the real identity information registration system for telephone users according to law. Basic telecom enterprises and mobile communication resale enterprises shall bear responsibility for agent real-name management and specify agents' registration responsibilities and breach measures in agreements.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.RealNameRegistration`, namespace `CnLaw.Semantics.AntiTelecomFraud.RealNameRegistration`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 9 para. 1 (real-name registration) | Telecom operator ∧ comprehensively implements real identity registration → para. 1 satisfied. | `art9_real_name_registration_iff`, `art9_real_name_registration_negated_iff`, `art9_real_name_registration_edges` |
| Article 9 para. 2 (agent management) | Basic/virtual telecom enterprise ∧ undertakes agent real-name management responsibility ∧ specifies responsibility and breach measures in agreement → para. 2 satisfied. | `art9_agent_management_iff`, `art9_agent_management_negated_iff`, `art9_agent_management_edges` |

**Outside this module.** The assessment of “telecom business operator”, “real identity registration system”, “basic telecom and mobile resale enterprises”, “agents” and “breach measures” — all determined by external norms or facts.

**Scope note.** Para. 1 of Article 9 is a two-way conjunction; para. 2 is a three-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RealNameRegistration`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.RealNameRegistration.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第009条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-real-name-registration.json`](../../../../data/semantic_coverage/anti-telecom-fraud-real-name-registration.json).

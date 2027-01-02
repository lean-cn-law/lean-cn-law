## Anti-Telecom Fraud Law Art. 6: responsibilities of all parties

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 6: the State Council establishes a working mechanism to coordinate combating and governance; local governments lead local work, determine objectives/tasks/mechanism and conduct comprehensive governance; public security organ leads, with financial, telecom, cyberspace and market regulation departments performing regulatory responsibilities for their industries; courts and procuratorates perform judicial/procuratorial functions; telecom operators, banks, non-bank payment institutions and internet service providers bear risk prevention duties, establish internal control and safety liability systems, and strengthen risk assessment for new businesses.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.Responsibilities`, namespace `CnLaw.Semantics.AntiTelecomFraud.Responsibilities`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 6 para. 1 (State Council mechanism) | Establishes working mechanism ∧ coordinates combating and governance → para. 1 satisfied. | `art6_state_council_mechanism_iff`, `art6_state_council_mechanism_negated_iff`, `art6_state_council_mechanism_edges` |
| Article 6 para. 2 (local governments) | Leads/organizes local work ∧ determines objectives/tasks/mechanism ∧ comprehensive governance → para. 2 satisfied. | `art6_local_government_iff`, `art6_local_government_negated_iff`, `art6_local_government_edges` |
| Article 6 para. 3 (police lead and regulators) | Led by public security organ ∧ departments perform regulatory responsibility ∧ responsible for industry work → para. 3 satisfied. | `art6_public_security_lead_iff`, `art6_public_security_lead_negated_iff`, `art6_public_security_lead_edges` |
| Article 6 para. 4 (courts and procuratorates) | Perform judicial/procuratorial functions ∧ prevent and punish fraud according to law → para. 4 satisfied. | `art6_courts_and_procuratorates_iff`, `art6_courts_and_procuratorates_negated_iff`, `art6_courts_and_procuratorates_edges` |
| Article 6 para. 5 (relevant operators) | Relevant operator ∧ risk prevention responsibility ∧ internal control/safety systems ∧ new business risk assessment → para. 5 satisfied. | `art6_business_operator_responsibility_iff`, `art6_business_operator_responsibility_negated_iff`, `art6_business_operator_responsibility_edges` |

**Outside this module.** The assessment of “working mechanism”, “objectives and tasks”, “regulatory responsibility”, “industry field”, “risk prevention responsibility”, “internal control and safety liability systems” and “risk assessment for new businesses” — all determined by external norms or facts.

**Scope note.** The five paragraphs of Article 6 are two-, three-, three-, two- and four-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Responsibilities`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.Responsibilities.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第006条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-responsibilities.json`](../../../../data/semantic_coverage/anti-telecom-fraud-responsibilities.json).

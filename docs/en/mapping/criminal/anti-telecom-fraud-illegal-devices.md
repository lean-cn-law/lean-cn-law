## Anti-Telecom Fraud Law Art. 14: prohibition of illegal devices/software and identification, blocking, reporting

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 14: no unit or individual may illegally manufacture, sell, provide or use the listed devices or software (bulk card insertion devices; caller ID changing/virtual dialing/illegal internet telephone access; bulk accounts/network address switching/verification platforms; other fraud devices). Telecom operators and internet service providers shall take technical measures to identify and block them and report to public security and industry authorities.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.IllegalDevices`, namespace `CnLaw.Semantics.AntiTelecomFraud.IllegalDevices`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 14 para. 1 (prohibited conduct) | Any unit/individual ∧ illegally manufactures/sells/provides/uses ∧ falls within listed categories → prohibition satisfied. | `art14_prohibited_conduct_iff`, `art14_prohibited_conduct_negated_iff`, `art14_prohibited_conduct_edges` |
| Article 14 para. 1 categories (1)–(4) | Any of categories (1)–(4) established → within listed devices/software. | `art14_device_categories_iff`, `art14_device_categories_negated_iff`, `art14_device_categories_edges` |
| Article 14 para. 2 (identification, blocking, reporting) | Telecom operator/internet service provider ∧ technical measures to identify/block ∧ reports to public security and industry authority → para. 2 satisfied. | `art14_provider_blocking_and_reporting_iff`, `art14_provider_blocking_and_reporting_negated_iff`, `art14_provider_blocking_and_reporting_edges` |

**Outside this module.** The assessment of the listed device/software categories — all determined by external norms or facts.

**Scope note.** Prohibited conduct and provider obligations are conjunctions; categories (1)–(4) are a disjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.IllegalDevices`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.IllegalDevices.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第014条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-illegal-devices.json`](../../../../data/semantic_coverage/anti-telecom-fraud-illegal-devices.json).

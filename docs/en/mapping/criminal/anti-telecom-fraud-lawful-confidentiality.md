## Anti-Telecom Fraud Law Art. 5: conduct according to law and confidentiality duties

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 5: anti-telecom fraud work shall be conducted according to law and safeguard the lawful rights of citizens and organizations. Relevant departments, units and individuals shall keep confidential state secrets, commercial secrets, personal privacy and personal information learned in the work.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.LawfulConfidentiality`, namespace `CnLaw.Semantics.AntiTelecomFraud.LawfulConfidentiality`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 5 para. 1 (lawful conduct) | Work conducted according to law ∧ safeguards rights → para. 1 satisfied. | `art5_lawful_conduct_iff`, `art5_lawful_conduct_negated_iff`, `art5_lawful_conduct_edges` |
| Article 5 para. 2 (confidentiality) | Relevant departments/units/individuals ∧ knows secrets/privacy/personal info ∧ keeps confidential → para. 2 satisfied. | `art5_confidentiality_iff`, `art5_confidentiality_negated_iff`, `art5_confidentiality_edges` |

**Outside this module.** The assessment of “according to law”, “lawful rights”, “state secrets, commercial secrets, personal privacy and personal information” — all determined by external norms or facts.

**Scope note.** Para. 1 of Article 5 is a two-way conjunction; para. 2 is a three-way conjunction. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.LawfulConfidentiality`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.LawfulConfidentiality.lean --check-downstream` (16 candidates: 16 valid, 0 invalid; killed 16/16, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第005条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-lawful-confidentiality.json`](../../../../data/semantic_coverage/anti-telecom-fraud-lawful-confidentiality.json).

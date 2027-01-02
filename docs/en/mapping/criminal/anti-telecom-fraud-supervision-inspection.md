## Anti-Telecom Fraud Law Art. 28: departmental supervision and inspection and lawful standardized conduct

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 28: finance, telecom and cyberspace departments shall supervise and inspect banks, non-bank payment institutions, telecom operators and internet service providers on their compliance with this Law according to their duties. Such supervision and inspection activities shall be conducted according to law and standards.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.SupervisionInspection`, namespace `CnLaw.Semantics.AntiTelecomFraud.SupervisionInspection`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 28 sentence 1 (supervision inspection) | Finance/telecom/cyberspace departments ∧ supervise institutions and operators on compliance with this Law according to duties → sentence satisfied. | `art28_supervision_inspection_iff`, `art28_supervision_inspection_negated_iff`, `art28_supervision_inspection_edges` |
| Article 28 sentence 2 (lawful and standardized conduct) | Supervision inspection activities ∧ conducted according to law and standards → sentence satisfied. | `art28_lawful_and_standardized_inspection_iff`, `art28_lawful_and_standardized_inspection_negated_iff`, `art28_lawful_and_standardized_inspection_edges` |

**Outside this module.** The assessment of “finance/telecom/cyberspace departments”, “according to duties”, “compliance with this Law” and “according to law and standards” — all determined by external norms or facts.

**Scope note.** Both sentences of Article 28 are two-way conjunctions. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.SupervisionInspection`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.SupervisionInspection.lean --check-downstream` (12 candidates: 12 valid, 0 invalid; killed 12/12, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第028条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-supervision-inspection.json`](../../../../data/semantic_coverage/anti-telecom-fraud-supervision-inspection.json).

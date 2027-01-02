## Anti-Telecom Fraud Law Art. 45: criminal liability of staff for abuse of power, neglect of duty or malpractice

The [Anti-Telecom and Online Fraud Law of the PRC](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html) (`cn_08_004`, adopted 2022-09-02, effective 2022-12-01), Article 45: staff of departments and units involved in anti-telecom fraud work who abuse power, neglect duties, engage in favoritism/malpractice, or commit other violations of this Law, if constituting a crime, shall be pursued for criminal liability according to law.

Module `CnLaw.Semantics.Criminal.AntiTelecomFraud.StaffLiability`, namespace `CnLaw.Semantics.AntiTelecomFraud.StaffLiability`. Distinct from the existing `AntiTelecomFraud` modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 45 (criminal liability of staff) | Staff of relevant departments/units ∧ abuse of power/neglect of duty/malpractice or other violation ∧ constitutes crime ∧ criminal liability pursued → Article 45 satisfied. | `art45_staff_liability_iff`, `art45_staff_liability_negated_iff`, `art45_staff_liability_edges` |

**Outside this module.** The assessment of “staff of relevant departments/units”, “abuse of power, neglect of duty or malpractice”, “other violations” and “constitutes a crime” — all determined by external norms or facts.

**Scope note.** Article 45 is a four-way conjunction. The model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.StaffLiability`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.StaffLiability.lean --check-downstream` (14 candidates: 14 valid, 0 invalid; killed 14/14, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_004/articles/第045条.md`; national coverage entries are in [`data/semantic_coverage/anti-telecom-fraud-staff-liability.json`](../../../../data/semantic_coverage/anti-telecom-fraud-staff-liability.json).

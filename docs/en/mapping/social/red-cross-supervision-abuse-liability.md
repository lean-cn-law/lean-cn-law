## Red Cross Law Art. 28: Liability of Government Department Staff for Abuse of Power etc.

[Red Cross Law of the PRC, Article 28](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201808/t20180830_780662.html) (`cn_06_009`, revised 2017-02-24, effective 2017-05-08).

Module `CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability` · namespace `CnLaw.Semantics.Social.RedCrossSociety.SupervisionAbuseLiability`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Disciplinary duty | Actor, relevant supervisory activity and at least one act. | `art28_disciplinary_duty_iff`, `art28_disciplinary_duty_negated_iff`, `art28_disciplinary_duty_edges` |
| Discipline | Duty and actual sanction of responsible persons. | `art28_disciplinary_sanction_iff`, `art28_disciplinary_sanction_negated_iff`, `art28_disciplinary_sanction_edges` |
| Criminal duty | Same actor, context and conduct, with a finding of crime. | `art28_criminal_duty_iff`, `art28_criminal_duty_negated_iff`, `art28_criminal_duty_edges` |
| Criminal action | Duty and actual pursuit of criminal responsibility. | `art28_criminal_liability_iff`, `art28_criminal_liability_negated_iff`, `art28_criminal_liability_edges` |
| Shared limit | Outside the supervisory context, all four results are negative. | `art28_outside_supervision` |

Use the same incident for every input. The actor must be a relevant department of a people’s government at any level or a member of its staff. The conduct must occur in supervision and management covered by the Red Cross Law. It must involve abuse of authority, neglect of duty or favouritism and malpractice. The supervisory remit and the nature of the conduct require evidence.

When these conditions hold, the supervisors directly in charge and other directly responsible personnel must be disciplined according to law. Check actual discipline separately. When the same conduct constitutes a crime, criminal responsibility must be pursued. Performance of this duty is a separate check. Criminal action does not depend on prior discipline. Discipline does not require a finding of crime.

Excluding Article 28 leaves liability under other laws open. The model does not determine the offence, sentence or individual attribution.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_06_009/articles/第028条.md`; national coverage registration is in [`data/semantic_coverage/red-cross-supervision-abuse-liability.json`](../../../../data/semantic_coverage/red-cross-supervision-abuse-liability.json).

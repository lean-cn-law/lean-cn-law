## Blood Donation Law Art. 21: Liability of Blood Stations Supplying Non-Compliant Blood

[Blood Donation Law of the PRC, Article 21](https://qpredcross.shqp.gov.cn/qpredcross/flfg/20230920/1138455.html) (`cn_04_032`, adopted 1997-12-29, effective 1998-10-01).

Module `CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability` · namespace `CnLaw.Semantics.Administrative.BloodDonation.BloodStationLiability`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Correction | Unlawful supply and an order by the competent authority. | `art21_correction_order_iff`, `art21_correction_order_negated_iff`, `art21_correction_order_edges` |
| Administrative measures | Unlawful supply, serious circumstances, transmission or serious risk, and both measures. | `art21_serious_consequences_iff`, `art21_serious_consequences_negated_iff`, `art21_serious_consequences_edges` |
| Criminal duty | The same unlawful supply constitutes a crime. | `art21_criminal_duty_iff`, `art21_criminal_duty_negated_iff`, `art21_criminal_duty_edges` |
| Performance | Duty and actual pursuit. The administrative threshold is independent. | `art21_criminal_liability_iff`, `art21_criminal_liability_negated_iff`, `art21_criminal_liability_edges`, `art21_branch_separation` |

Use the same supply incident for all checks. A blood station violates the Blood Donation Law and supplies a medical institution with blood below national standards. The health authority of a people’s government at or above county level orders correction. The first query checks the conduct and that order together.

Rectification within a deadline and administrative discipline additionally require serious circumstances and either transmission of a blood-borne disease or a serious risk of transmission. The performance query checks both rectification and lawful discipline of the supervisors directly in charge and other directly responsible personnel.

The criminal clause has a separate trigger. Where the same unlawful supply constitutes a crime, criminal responsibility must be pursued according to law. Actual pursuit is checked separately. The finding of a crime must be established for that incident. Administrative measures and their additional threshold do not determine it. The model does not decide the offence, attribution or sentence.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_04_032/articles/第021条.md`; national coverage registration is in [`data/semantic_coverage/blood-donation-station-liability.json`](../../../../data/semantic_coverage/blood-donation-station-liability.json).

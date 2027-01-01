## Sports Law Art. 112: misconduct liability and handling of sports-event gambling

[Sports Law of the PRC, Article 112](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_857b9a2fc0e040c691f6f03eaac18644.html) (`cn_04_025`, revised 2022-06-24, effective 2023-01-01).

Module `CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability` · namespace `CnLaw.Semantics.Administrative.Sports.MisconductAndGamblingLiability`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Ordinary duty | Covered person, violation and misconduct. | `art112_ordinary_duty_iff`, `art112_ordinary_duty_negated_iff`, `art112_ordinary_duty_edges` |
| Ordinary performance | Applicable and handled, independently of listing. | `art112_misconduct_liability_iff`, `art112_misconduct_liability_negated_iff`, `art112_misconduct_liability_edges`, `art112_ordinary_independent` |
| Listing duty | Common prerequisites and both aggravating factors. | `art112_listing_duty_iff`, `art112_listing_duty_negated_iff`, `art112_listing_duty_edges` |
| Listing performance | Required and completed by the proper authority. | `art112_listing_performed_iff`, `art112_listing_performed_negated_iff`, `art112_listing_performed_edges` |
| Monetary sanctions | Common prerequisites and unlawful proceeds. | `art112_penalty_duty_iff`, `art112_penalty_duty_negated_iff`, `art112_penalty_duty_edges` |
| Performance | Separate checks for confiscation and the inclusive fine band. | `art112_penalty_iff`, `art112_penalty_negated_iff`, `art112_penalty_edges` |
| Gambling | The conduct occurred and public security organs acted lawfully. | `art112_gambling_liability_iff`, `art112_gambling_liability_negated_iff`, `art112_gambling_liability_edges` |

The first paragraph shares three prerequisites. An athlete, coach or referee must have violated the Sports Law and engaged in the specified misconduct, including fraud or malpractice. The sports organization must then handle the matter under the applicable rules. Actual handling is checked separately.

With the same prerequisites, both serious circumstances and a grave adverse social impact require the sports administration of a people’s government at or above the county level to place the person on the list restricting or prohibiting participation in competitive sports. Required listing and completed listing are distinct. Neither factor changes the result for ordinary handling.

Unlawful proceeds call for confiscation and a fine, independently of the listing threshold. The two results check confiscation and the inclusive fine range of RMB 10,000 to 100,000. Both measures are required. Supply a known amount in fen. Zero means no fine was imposed. An unknown amount cannot be entered as zero. Interpret negative performance results together with applicability.

Paragraph 2 separately requires public security organs to investigate and deal with gambling using sports events. Its query checks both that conduct and actual enforcement.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_025/articles/第112条.md`; national coverage entries are in [`data/semantic_coverage/sports-misconduct-and-gambling-liability.json`](../../../../data/semantic_coverage/sports-misconduct-and-gambling-liability.json).

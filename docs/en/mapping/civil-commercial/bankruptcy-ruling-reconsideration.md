## Enterprise Bankruptcy Law Art. 66: application for reconsideration of court rulings

[Enterprise Bankruptcy Law of the PRC, Article 66](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html) (`cn_03_020`, effective 2007-06-01).

Module `CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration` · namespace `CnLaw.Semantics.Bankruptcy.RulingReconsideration`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Ruling and amount | No threshold for paragraph 1. For paragraph 2, twice the claim must reach the positive total. | `art66_ruling_threshold_iff`, `art66_ruling_threshold_negated_iff`, `art66_ruling_threshold_edges` |
| Application | A qualifying creditor who objects may apply to the issuing court within fifteen days. | `art66_ruling_reconsideration_iff`, `art66_ruling_reconsideration_negated_iff`, `art66_first_ignores_amounts`, `art66_ruling_reconsideration_edges` |
| Effect | Pending reconsideration has no suspensive effect. | `art66_no_automatic_stay_iff`, `art66_no_automatic_stay_negated_iff`, `art66_no_automatic_stay_edges` |

Identify the ruling first. The amount is immaterial under Article 65(1). For Article 65(2) the applicant’s claim must reach half the total unsecured claims. Compare twice the claim with that total in fen, without rounding. An unknown amount or a zero denominator leaves the ratio unresolved. The model does not determine claim amounts or whether several creditors may aggregate them.

Both routes require a creditor who objects to the ruling and remains within fifteen days of its announcement or receipt of notice. The right is to apply to the court that issued the ruling. Supply the legally computed day count. The starting event, any extension and actual filing are separate questions.

Once the reconsideration period begins and until it ends, reconsideration does not suspend enforcement. This result leaves actual enforcement and other grounds for suspension open.

**Citation check.** All quotations were checked verbatim against `corpus/enterprise_bankruptcy_law.md`, Article 66; national coverage entries are in [`data/semantic_coverage/bankruptcy-ruling-reconsideration.json`](../../../../data/semantic_coverage/bankruptcy-ruling-reconsideration.json).

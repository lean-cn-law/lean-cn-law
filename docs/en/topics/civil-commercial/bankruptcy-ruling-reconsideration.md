# Application for reconsideration of court rulings: Enterprise Bankruptcy Law Art. 66

[中文](../../../topics/civil-commercial/bankruptcy-ruling-reconsideration.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/RulingReconsideration.lean) · [Mapping](../../mapping/civil-commercial/bankruptcy-ruling-reconsideration.md)

[Enterprise Bankruptcy Law of the PRC, Article 66](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html) (`cn_03_020`, effective 2007-06-01).

## Rule and limits

Identify the ruling first. The amount is immaterial under Article 65(1). For Article 65(2) the applicant’s claim must reach half the total unsecured claims. Compare twice the claim with that total in fen, without rounding. An unknown amount or a zero denominator leaves the ratio unresolved. The model does not determine claim amounts or whether several creditors may aggregate them.

Both routes require a creditor who objects to the ruling and remains within fifteen days of its announcement or receipt of notice. The right is to apply to the court that issued the ruling. Supply the legally computed day count. The starting event, any extension and actual filing are separate questions.

Once the reconsideration period begins and until it ends, reconsideration does not suspend enforcement. This result leaves actual enforcement and other grounds for suspension open.

## Examples and boundaries

- A creditor objects on day 10 with a claim of 100 fen and a total of 1,000 fen. Article 65(1) qualifies. Article 65(2) falls short.
- Under Article 65(2), 500/1,000 qualifies on day 15 and is late on day 16. A claim of 499 falls short. A total of 1,001 requires at least 501.
- Unknown amounts do not affect Article 65(1). An unclassified ruling leaves eligibility open if the other requirements hold.
- When the period ends the rule for pending reconsideration no longer applies. This does not change the application test.

## Verification

`lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration`

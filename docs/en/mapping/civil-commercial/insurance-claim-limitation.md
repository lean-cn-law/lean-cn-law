## Insurance Law Art. 26: Limitation Periods for Insurance Benefit Claims

[Insurance Law of the PRC, Article 26](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html) (`cn_03_010`, amended and effective 2015-04-24). Calendar rules follow [Civil Code, Articles 200–203](https://www.court.gov.cn/zixun/xiangqing/233181.html).

Module `CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods` · namespace `CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Calendar check | Apply the calendar, rollover and cutoff. Preserve the reason for uncertainty. | `art26_timing_iff`, `art26_timing_unknown_iff` |
| Paragraph 1 | Non-life indemnity or payment to the insured or beneficiary, two years. | `art26_non_life_limitation_iff`, `art26_non_life_limitation_negated_iff`, `art26_non_life_limitation_edges` |
| Paragraph 2 | Life insurance payment to the insured or beneficiary, five years. | `art26_life_limitation_iff`, `art26_life_limitation_negated_iff`, `art26_life_limitation_edges` |

Article 26 gives two years for a claim by the insured or a beneficiary against the insurer for indemnity or payment under insurance other than life insurance. The period for such a claimant seeking payment under life insurance is five years. The type of insurance, claimant and relief sought require evidence.

Establish when the claimant knew or should have known of the insured event. Exclude that day when counting. The Gregorian period ends on the corresponding day of the due month, or on its last day if there is no corresponding day. A statutory holiday moves the deadline to the day after the holiday ends. The cutoff is 24:00 or the close of business if business hours apply. Supply both times as minutes into the day. Equality is timely.

Use a verified calendar that accounts for weekends and adjusted working days. Invalid dates, a request preceding the knowledge date, absent or conflicting calendar entries, missing time on the last day or exhaustion of the rollover search leave timing undetermined. Read this alongside the coverage and claimant conditions. The scope excludes suspension, interruption, extension and disputes about the applicable limitation rule. Timing alone does not decide liability or the outcome of litigation.

**Source quotation check.** Every quotation in this module was checked verbatim against `corpus/national/cn_03_010/articles/第026条.md`; national coverage registration is in [`data/semantic_coverage/insurance-claim-limitation.json`](../../../../data/semantic_coverage/insurance-claim-limitation.json).

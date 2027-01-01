# Limitation periods for insurance benefit claims: Insurance Law Art. 26

[中文](../../../topics/civil-commercial/insurance-claim-limitation.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Insurance/ClaimLimitationPeriods.lean) · [Mapping shard](../../mapping/civil-commercial/insurance-claim-limitation.md)

[Insurance Law of the PRC, Article 26](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html) (`cn_03_010`, amended and effective 2015-04-24). Calendar rules follow [Civil Code, Articles 200–203](https://www.court.gov.cn/zixun/xiangqing/233181.html).

## Rule and limits

Article 26 gives two years for a claim by the insured or a beneficiary against the insurer for indemnity or payment under insurance other than life insurance. The period for such a claimant seeking payment under life insurance is five years. The type of insurance, claimant and relief sought require evidence.

Establish when the claimant knew or should have known of the insured event. Exclude that day when counting. The Gregorian period ends on the corresponding day of the due month, or on its last day if there is no corresponding day. A statutory holiday moves the deadline to the day after the holiday ends. The cutoff is 24:00 or the close of business if business hours apply. Supply both times as minutes into the day. Equality is timely.

Use a verified calendar that accounts for weekends and adjusted working days. Invalid dates, a request preceding the knowledge date, absent or conflicting calendar entries, missing time on the last day or exhaustion of the rollover search leave timing undetermined. Read this alongside the coverage and claimant conditions. The scope excludes suspension, interruption, extension and disputes about the applicable limitation rule. Timing alone does not decide liability or the outcome of litigation.

## Examples and boundaries

These calendars are hypothetical.

- Use 2024-03-11 for knowledge under non-life insurance and 2021-03-11 under life insurance. If 2026-03-11 is a working day, both periods end then. With a 17:00 closing time, 17:00 is timely and 17:01 is late. March 12 and 13 are late too.
- If March 11 is a statutory holiday and work resumes on March 12, a request before closing on March 12 is timely. March 13 is late.
- For knowledge on 2024-02-29 the relevant months have no February 29. Assuming working month ends, the deadlines are 2026-02-28 and 2029-02-28.

## Verification

`lake build CnLaw.Semantics.CivilCommercial.Insurance.ClaimLimitationPeriods`

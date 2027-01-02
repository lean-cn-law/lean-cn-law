## How does Schedule 1 apply to four categories of non-resident income?

Module `CnLaw.Findings.NationalAudit.NonresidentIncomeTax`, namespace `CnLaw.Findings.NationalAudit.NonresidentIncomeTax`.

[Review of economic law item 39](https://github.com/lean-cn-law/lean-cn-law/issues/445#issuecomment-7720987878) explains that the [initial calculation](../../../../CnLaw/Findings/NationalAudit/Economic.lean) for `532aaf0e8b05` matched only the body of Articles 2 and 3. Schedule 1 Note 2 of the [Individual Income Tax Law](https://www.chinatax.gov.cn/chinatax/n810219/n810744/n3752930/n3752974/c3970366/content.html) (2018 amendment, rules from 1 January 2019) expressly applies the monthly conversion to four categories of non-resident income. The missing matches do not establish a statutory gap.

Apply Articles 2(2), 3, 6(1)(2), 6(2) and 11(2) together with [Article 9 of the withholding measures](https://12366.chinatax.gov.cn/bzds/069/069-5-5.html). Assume verified non-resident status, taxable domestic income, ordinary treatment and no other deductions or relief. Each row is a separate CNY 30,000 example.

| Income | Taxable base | Tax |
| --- | ---: | ---: |
| One month's salary and wages | 30,000 − 5,000 = CNY 25,000 | CNY 3,590 |
| One service payment | 30,000 × 80% = CNY 24,000 | CNY 3,390 |
| One author's remuneration payment | 30,000 × 80% × 70% = CNY 16,800 | CNY 1,950 |
| One royalty payment | 30,000 × 80% = CNY 24,000 | CNY 3,390 |

The [proofs](../../../../CnLaw/Findings/NationalAudit/NonresidentIncomeTax.lean) divide each annual cutoff by twelve and retain the rates. At CNY 30,000 gross monthly salary, the base stays in the 20% bracket with a CNY 1,410 quick deduction. For one fen more, only the excess attracts 25%.

| Check | Theorems |
| --- | --- |
| Four monthly or per-occurrence calculations and preservation of the other five categories | `note_covers_iff`, `other_rates`, `four_bases` |
| Seven brackets, rates, quick deductions and equivalence with summing marginal amounts | `converted_rows`, `monthly_valid`, `monthly_marginal`, `exact_monthly_tax` |
| Tax and the base net of tax are nondecreasing. Each cutoff is checked one fen on each side | `tax_and_net_monotone`, `six_edges` |
| Equal gross amounts, the wage deduction boundary and precision for one-fen payments | `same_gross`, `sub_fen` |

Inputs are whole fen. Base units of 1/25 fen and tax units of 1/2500 fen retain precision before administrative rounding. Changes of residence, sourcing, attribution periods, grouping into occurrences, special compensation and treaty relief require separate checks.

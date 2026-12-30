## Detecting omissions and improper pooling in budget preparation

Module `CnLaw.Semantics.Economic.Budget.Compilation`, namespace `CnLaw.Semantics.Budget.Compilation`.

[Budget Law of the People’s Republic of China](https://sjj.beijing.gov.cn/zwxx/zcwj/xflfg/202611/t20261103_4930559.html) (`cn_05_019`, second amendment effective 2018-12-29). The text published by the Beijing Municipal Audit Office was checked against the repository paragraph by paragraph on 2026-12-30. [Liaoning’s audit authority](https://sjt.ln.gov.cn/sjt/sjzc/flfg/2026092410042787974/index.shtml) also publishes this edition. See [worked examples](../../topics/economic/budget-compilation.md).

| Provision | Test and limits | Proof |
| --- | --- | --- |
| 4(1) | Revenue and expenditure make up a budget. The government must include both sides under the second paragraph. | `budget_scope_correspondence` |
| 4(2) | Check every government receipt and expenditure. Both lists must be certified exhaustive and every item included. One known omission suffices even if the other list is uncertain. | `budget_both_sides`, `budget_known_omission`, `budget_scope_correspondence` |
| 5(1) | The catalogue lists four budgets. Under the second paragraph, all four are checked for completeness and independence. The three other than the general public budget also require a link to it. | `budget_catalogue_roles` |
| 5(2) | Check completeness and independence for all four budgets. Check how the government fund, state capital operations and social insurance fund budgets each connect to the general public budget. The first check can pass while the state capital link remains uncertain. | `budget_four_books`, `budget_three_links`, `budget_no_self_link`, `budget_catalogue_roles` |
| 8(1) | Include the department’s own budget and every subordinate unit’s budget. With the former included, an empty roster passes if there are demonstrably no units and remains unresolved without that evidence. | `budget_unit_roster`, `budget_empty_roster` |
| 9(1) | For one receipt, check the legal basis, time window, specified payers, collection method and earmarking for a particular public undertaking. A known failure is decisive. Missing evidence alone leaves the test open. | `budget_fund_match` |
| 9(2) | Pooling two distinct fund projects without a breakdown fails the separation test. The project may still meet all three other checks by taking account of revenue and actual spending needs and limiting expenditure according to revenue. | `budget_fund_pooling`, `budget_fund_bases` |
| 10(1) | Check whether the funds are returns on state capital and whether spending is planned against those returns. A transfer provision alone cannot prove their origin. | `budget_capital_match` |
| 10(2) | Even a draft prepared on the balance principle with no deficit listed must provide for a transfer to the general public budget. Unverified provision leaves the result open. Confirmed absence fails. Actual payment is separate. | `budget_capital_requirements` |
| 11(1) | For an individual receipt, contributions, a general public budget allocation or another verified means of raising funds may establish the source. Separate evidence must establish dedicated use for social insurance. An unknown source remains open. | `budget_insurance_match` |
| 11(2) | Keep entries separate if either pooling level or insurance scheme differs. For pooled entries in one scheme, a different level establishes improper pooling and an unknown level leaves it unresolved. The joint test requires separation where due and budget balance. | `budget_insurance_dimensions`, `budget_insurance_joint`, `budget_same_project_contrast` |

Preparation tests concern records of known scope in one year. Missing or conflicting evidence leaves the affected fact unresolved. Lack of certification leaves the extent of a list open. Articles 9 and 11 test one pair at a time. Aggregation that preserves the breakdown is allowed by this test. A complete review requires checking all relevant pairs.

See Articles 3 and 35–39 of the [Implementing Regulations](https://app.www.gov.cn/govdata/gov/202008/20/461993/article.html), effective 2020-10-01 under Article 97. Fund budgets can include prior-year balances and social insurance requires actuarial consideration. The revenue constraint, balance and coordination are externally assessed. The model neither subtracts current expenditure from current own-source revenue to decide compliance nor sets a transfer ratio. Proofs cover only the listed conditions.

The preparation tests assume that the records have been assigned to their respective budgets. The first paragraphs of Articles 9–11 can be checked separately while attribution remains open. Those checks concern only the selected funds and their use.

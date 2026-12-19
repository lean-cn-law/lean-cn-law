## When may a securities firm offer margin financing and securities lending?

Module `CnLaw.Semantics.Economic.SecuritiesCompany.MarginBusiness`, namespace `CnLaw.Semantics.SecuritiesCompany.MarginBusiness`.

The [Securities Law of the People's Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html) (`cn_03_013`) was revised and promulgated on 2019-12-28 and took effect on 2020-03-01. The [securities regulator's database](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?navbarId=1&secFutrsLawId=0fc431a2a10b47909beef058f6ac3335) listed this edition as effective on review on 2026-12-19. The quoted passages match the pinned mirror `lexifina/china-law@8cfb75cf/法律/证券法`.

Consider a firm with establishment approval that applied on time for a securities business permit but has yet to obtain it. Article 118(2) does not bar the activity on that ground. Article 119(3) still bars operations. Even with a permit, the firm must check the scope of authorization.

| Provision | Test and limits | Proof |
| --- | --- | --- |
| 118(2) | The prohibition covers any entity or individual conducting securities business in the name of a securities firm without establishment approval. Both facts are required. | `firm_name_ban_bounds` |
| 119(3) | Count legally chargeable days from receipt of the business licence to filing with the securities regulator under the State Council. The inclusive 15-day limit admits 0, 14 and 15 days. Day 16 is late. | `permit_filing_window`, `permit_filing_neighbors` |
| 119(3) | Without a filing or verified count, timeliness remains open. The bar on unlicensed operations is checked separately. Both results stay open for an unconfirmed or out-of-scope actor. | `permit_missing_days`, `permit_wrong_subject` |
| 120(1)(5) | The firm needs a permit and authorization covering margin financing and securities lending. Approval for other business alone fails this test. | `margin_entry_bounds`, `timely_filing_no_margin`, `margin_permit_independence` |
| 122 | Check each of 8 matters separately. They cover changes in business scope, major shareholder or actual controller, merger, division, suspension, dissolution and bankruptcy. Approval satisfies an existing requirement. If expansion changes scope and the same approval covers both questions, a permit holder fails the entry test exactly when that approval is missing. | `firm_change_review`, `margin_expansion_gap` |
| 123(2) | Financing or a guarantee for a shareholder or its affiliate calls for review. The exception requires compliant margin business for the firm's own client. For an affiliated client, unknown compliance leaves the prohibition open on a margin transaction. Ordinary financing remains prohibited. | `related_funding_target`, `related_funding_exception`, `related_margin_pending` |
| 128(1) | Sound internal controls and effective safeguards against both firm–client and inter-client conflicts are required. One measure may cover both. | `firm_conflict_controls` |

Unresolved conflicting evidence makes the fact unknown. Firm-specific conclusions stay open for unconfirmed or out-of-scope actors. The beneficiary relationship under Article 123 can still be checked. Counting conventions, extensions and elapsed days are verified externally. The model does not decide overdue non-filing, establishment criteria, other business permissions, commingling or penalties.

Article 12(2) and (4) of the [margin business measures](https://www.csrc.gov.cn/csrc/c106256/c1654005/1654005/files/348d63279bf04b8cb224718d26a4f73c.pdf) separately restrict credit account opening and qualify shareholder status for that rule. Article 53 made the measures effective upon promulgation on 2015-07-01. The model does not transfer that definition to Article 123. Compliance needs separate verification. Clearing this prohibition alone cannot authorize account opening.

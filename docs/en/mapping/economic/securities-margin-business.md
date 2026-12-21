## When may a securities firm offer margin financing and securities lending?

Module `CnLaw.Semantics.Economic.SecuritiesCompany.MarginBusiness`, namespace `CnLaw.Semantics.SecuritiesCompany.MarginBusiness`.

The [Securities Law of the People's Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html) (`cn_03_013`) was revised and promulgated on 2019-12-28 and took effect on 2020-03-01. The [securities regulator's database](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?navbarId=1&secFutrsLawId=0fc431a2a10b47909beef058f6ac3335) listed this edition as effective on review on 2026-12-19. The quoted passages match the pinned mirror `lexifina/china-law@8cfb75cf/法律/证券法`.

Can approval for another business cover a licensed firm’s expansion into margin financing and securities lending? If the expansion changes the firm’s business scope, check that change separately. The link between Articles 122 and 120 assumes the same approval fact covers both the change and the new business.

| Provision | Test and limits | Proof |
| --- | --- | --- |
| 122 | Check each of eight matters separately. These are changes in business scope, major shareholders or actual control, merger, division, suspension, dissolution and bankruptcy. Approval leaves the requirement in place. | `firm_change_review` |
| 122 with 120(1)(5) | For a licensed firm, confirmed, denied or unknown approval gives a positive, negative or pending entry result respectively. The approval gap is absent, present or pending. A confirmed lack of either approval or a licence defeats entry. Approval of the other seven matters cannot substitute. | `margin_expansion_gap`, `margin_expansion_access` |
| 128(1) | Sound internal controls and effective safeguards against both firm–client and client–client conflicts are required. One measure may cover both. With sound controls and effective firm–client safeguards, unknown client–client effectiveness leaves the result pending. Known ineffectiveness defeats it. | `firm_conflict_controls`, `margin_controls_pending` |

The [securities business model](../civil-commercial/securities-company-controls.md) supplies Articles 118, 119, 120 and 123. Even with establishment approval and filing on day 15, operating without a licence triggers the prohibition. For a shareholder who is also a client, the exception for compliant margin financing leaves a separate guarantee prohibited. Entry can coexist with ineffective safeguards. Article 128(2) addresses mixed operations separately.

The table leaves results pending if securities firm status is denied or unknown. Unresolved evidence is treated as unknown. The model draws no inference about the number of approval documents, permission to open an account or the actual absence of conflicts.

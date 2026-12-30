---

## Red Cross property, support and fundraising

Read the [Red Cross Society Law](https://www.huaihua.gov.cn/hsz/c135700/202308/45ca64bcf9bf4911aee89885a356790a.shtml) with its [commencement provision](https://qpredcross.shqp.gov.cn/qpredcross/flfg/20190304/478577.html). Sources of property, state support, fundraising and the prohibition have separate tests.

Module and theorem prefix `CnLaw.Semantics.Social.RedCross.PropertyAndFundraising`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 17 | Principal sources include membership dues, donations of money or goods by organizations or individuals at home or abroad, income from movable and immovable property, government appropriations and other lawful income. Compare the combined list with each item. | `sources_match_items`, `listed_source_iff`, `listed_source_excluded` |
| Art. 17(1)(5) | The residual category requires evidence of both other income and its lawfulness. | `other_income_needs_legality` |
| Art. 18 | The state supports public benefit undertakings established by the Red Cross and consistent with its mission. | `support_gap_iff`, `support_gap_excluded`, `purpose_alignment_matters` |
| Art. 19 | The Red Cross may raise funds lawfully. Check the proposed activity against applicable Charity Law provisions and other legal requirements. | `fundraising_allowed_iff`, `fundraising_allowed_excluded` |
| Art. 19 | Fundraising must comply with the relevant Charity Law provisions. Link the two tests only on the same actor and compliance facts. | `charity_gap_iff`, `charity_gap_excluded`, `permission_rules_out_same_charity_gap` |
| Art. 17(1)(2) and Art. 19 | An overseas donation can occur without solicitation. | `gift_without_solicitation` |
| Art. 25 | No organization or individual may privately divide, divert, withhold or appropriate Red Cross property. Establish ownership separately. | `prohibited_use_iff`, `prohibited_use_excluded`, `ownership_is_separate` |
| Arts. 17 to 19 and 25 | Pin the provisions, item numbers and edition for ten excerpts. | `property_sources` |

---

## 红十字会的财产来源、公益扶持和募捐

依据[红十字会法](https://www.huaihua.gov.cn/hsz/c135700/202308/45ca64bcf9bf4911aee89885a356790a.shtml)及[修订施行依据](https://qpredcross.shqp.gov.cn/qpredcross/flfg/20190304/478577.html)。来源列项、国家扶持、募捐与财产禁令各有独立要件。

模块和定理前缀为 `CnLaw.Semantics.Social.RedCross.PropertyAndFundraising`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第17条 | 主要来源包括会员会费、境内外组织和个人捐赠的款物、动产和不动产收入、人民政府拨款及其他合法收入。核对合录内容与各项。 | `sources_match_items`、`listed_source_iff`、`listed_source_excluded` |
| 第17条第1款第5项 | 在其他收入路径中，收入性质和合法性均须查明。 | `other_income_needs_legality` |
| 第18条 | 国家扶持红十字会兴办且与其宗旨相符的公益事业。 | `support_gap_iff`、`support_gap_excluded`、`purpose_alignment_matters` |
| 第19条 | 红十字会可以依法募捐，判断拟议活动时核对慈善法有关规定及其他适用条件。 | `fundraising_allowed_iff`、`fundraising_allowed_excluded` |
| 第19条 | 实际开展的募捐应符合慈善法有关规定。只有主体和合规事实相同时，才将两项判断联立。 | `charity_gap_iff`、`charity_gap_excluded`、`permission_rules_out_same_charity_gap` |
| 第17条第1款第2项、第19条 | 有境外捐赠也可能没有进行募捐。 | `gift_without_solicitation` |
| 第25条 | 任何组织和个人不得私分、挪用、截留或者侵占红十字会的财产。财产归属另查。 | `prohibited_use_iff`、`prohibited_use_excluded`、`ownership_is_separate` |
| 第17至19条、第25条 | 十处引文对应的条款、项号和版本。 | `property_sources` |

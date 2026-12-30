---

## 社区家长学校与家庭教育社会支持

[家庭教育促进法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5e7f62e58b53493da4a434e840eef947.html)第 9、38 条于 2021 年 10 月 23 日通过，[2022 年 1 月 1 日施行](https://www.court.gov.cn/xinshidai/xiangqing/328051.html)。见[村委会案例](../../topics/social/family-education-community-guidance.md)。

模块和定理前缀为 `CnLaw.Semantics.Social.FamilyEducation.CommunityGuidance`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第38条 | 居民委员会或村民委员会均是本条明示的主体。没有列在这里的组织仍可能依其他规定提供服务。 | `committee_scope_iff` |
| 第9条 | 工会、共青团、残联、科协、关工委、居委会、村委会及另经认定的其他适格组织负有社会支持义务。 | `support_scope_iff`、`support_scope_excluded` |
| 第9条 | 居委会、村委会都负有社会支持义务。工会也在本条范围内，但仅凭工会身份不能进入社区条款的主体范围。未列名组织的适格性待核时保留待核。 | `committees_included`、`union_and_unlisted` |
| 第9条 | 义务主体须结合自身工作，积极开展家庭教育工作并提供社会支持。核查期间内任一方面确未落实，即有相应缺口。 | `support_gap_iff` |
| 第38条 | 两类委员会可以依托城乡社区公共服务设施设站。除社区家长学校外，其他适格的家庭教育指导服务站点也可计入。 | `site_record_iff`、`other_site` |
| 第38条 | 未设站不能单独决定社会支持义务的履行情况。须另核期间内的整体工作。 | `no_site_inference` |
| 第38条 | 宣传记录要看是否配合家庭教育指导机构组织，内容是否为家庭教育知识，受众是否为居民或村民。 | `outreach_iff`、`outreach_excluded` |
| 第38条 | 指导服务须查明与同一未成年人的关系和实际服务事实。父母或其他监护人均可成为服务对象。 | `guidance_iff`、`guidance_excluded` |
| 第38条 | 已经配合开展知识宣传，仍不能推定已向所查监护人提供指导。 | `separate_events` |
| 第9条 | 核对社会支持义务和社区指导条款的版本、条号与共同主体的参照出处。 | `community_sources` |

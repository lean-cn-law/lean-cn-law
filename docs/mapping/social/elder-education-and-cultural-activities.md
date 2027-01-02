---

## 老年教育与群众性文体娱乐活动

[老年人权益保障法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_3c63a2ea4deb48c3810cfe7390a591e8.html)第 71、72 条按[2018 年 12 月 29 日修正施行的文本](https://www.12371.cn/2018/12/30/ARTI1546152267123348.shtml)核对。第 2 条复用已有身份判断。跨条行列明所涉条款，按首条登记。

模块和定理前缀为 `CnLaw.Semantics.Social.ElderCare.EducationAndParticipation`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第71条第1款及第2条 | 年龄按周岁计算。年满六十岁的公民享有本法规定的继续受教育权。未达到年龄要求或公民身份被否定时，排除本条适用。 | `study_right_iff`、`study_right_excluded` |
| 第71条第1款及第2条 | 满六十周岁即达到年龄要求。年龄未核实或公民身份待核时，另一条件成立仍不足以确认主体。 | `study_right_at_sixty` |
| 第71条第2款 | 国家发展老年教育，将其纳入终身教育体系，鼓励社会办好各类老年学校。 | `policy_gap_iff`、`policy_gap_excluded` |
| 第71条第3款 | 各级人民政府对老年教育应当加强领导、统一规划、加大投入。 | `government_gap_iff`、`government_gap_excluded` |
| 第71条第2、3款 | 国家层面的制度措施与某一政府的教育工作可以分别出现缺口。鼓励社会办学的证据还可能不足。 | `policy_and_government_can_diverge` |
| 第72条 | 就一项具体活动，核查国家和社会所采取的措施、文化体育娱乐性质、群众性、适老性和丰富老年人精神文化生活的目的。 | `purpose_match_iff`、`purpose_match_excluded` |
| 第72条 | 群众性体育活动仍需适合老年人。明确不适合和适老性待核分别处理。 | `adaptation_matters` |
| 第71条第3款及第72条 | 文化活动符合第72条目的，老年教育投入是否加大仍须另行查证。 | `activity_does_not_settle_investment` |
| 第71条第1至3款及第72条 | 核对四处引文的条款位置和版本。 | `education_and_activity_sources` |

---

## 妇女文化教育权利、扫盲与文化参与

依据[妇女权益保障法](https://gzca.miit.gov.cn/zwgk/zcwj/zcfg/art/2022/art_47b4c78a8f52484587e1b198c52fa909.html)及[修订施行依据](https://www.12371.cn/2022/10/30/ARTI1667123252677297.shtml)。第 35 条区分权利与保障，第 38 条核对政府工作，第 40 条核对活动所涉单位。

模块和定理前缀为 `CnLaw.Semantics.Social.WomenEducationEmployment.LiteracyAndCulturalRights`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第35条 | 妇女就文化或教育事项享有与男子平等的权利。 | `equality_right_iff`、`equality_right_excluded` |
| 第35条 | 国家对文化和教育两方面均负平等保障责任，保障欠缺不消灭权利。 | `guarantee_gap_iff`、`guarantee_gap_excluded`、`entitlement_despite_gap` |
| 第38条 | 各级人民政府应当依规把扫除妇女中的文盲、半文盲工作纳入扫盲和扫盲后继续教育规划。 | `plan_gap_iff`、`plan_gap_excluded` |
| 第38条 | 采用符合妇女特点的组织形式和工作方法，组织、监督有关部门具体实施。 | `implementation_gap_iff`、`implementation_gap_excluded` |
| 第38条 | 规划内容与实施工作分别判断，已有组织工作也可能缺少监督。 | `literacy_plan_and_action_can_diverge` |
| 第40条 | 国家机关、社会团体和企业事业单位应当执行国家有关规定，保障妇女从事科学、技术、文学、艺术和其他文化活动时享有与男子平等的权利。 | `participation_gap_iff`、`participation_gap_excluded`、`other_cultural_activity_matters` |
| 第35、38、40条 | 三处引文的版别与条款对应。 | `literacy_sources` |

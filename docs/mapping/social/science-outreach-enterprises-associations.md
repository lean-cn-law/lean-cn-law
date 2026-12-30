## 科技企业科普、企业资源开放与专业团体活动

依据[科学技术普及法](https://most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/202412/t20241226_192778.html)第23、24条和[主席令第四十三号](https://wap.miit.gov.cn/xwfb/szyw/art/2024/art_720e5629484043c3b96ffde00da75ccb.html)。每项只判断对应的义务缺口、鼓励方向或许可范围。一般科普责任另见第7、19条。

模块和定理前缀为 `CnLaw.Semantics.Social.SciencePopularization.EnterprisesAndAssociations`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第23条第1款 | 科技企业是否把科普作为履行社会责任的重要内容，单独检查这一项有无缺口。 | `priority_gap_iff`、`priority_gap_excluded` |
| 第23条第1款 | 按所查期间判断活动有无开展、是否面向公众、是否结合科技创新和职工技能培训。只做内部培训仍可能有缺口。 | `activity_gap_iff`、`activity_gap_excluded`、`internal_training` |
| 第23条第2款 | 企业把自身科技资源转化为科普资源属于受鼓励的做法，核对资源归属和实际转化。 | `conversion_iff`、`conversion_excluded` |
| 第23条第2款 | 向公众开放科研或生产设施符合鼓励方向。两类设施分别可以适用。 | `access_iff`、`access_excluded` |
| 第23条第2款 | 有条件的企业可以设立向公众开放的科普场馆和设施。核对所提方案的范围及其条件。 | `permission_iff`、`permission_excluded` |
| 第23条第2款 | 其他事实固定时，科技属性不改变本款三项判断。开放生产线与设馆条件待核可以并存。 | `second_paragraph_scope`、`access_without_permission_finding` |
| 第23条 | 区分科技企业义务与企业受鼓励和获许可的做法，核对两款出处。 | `enterprise_sources` |
| 第24条 | 核查自然科学或社会科学类社会团体等组织开展专业领域科普、促进科学技术普及推广的工作有无缺项。 | `professional_gap_iff`、`professional_gap_excluded` |
| 第24条 | 仅出席不等于组织开展，所查主体是否落入开放列举的范围不明时保留待核。核对条款。 | `attendance_and_scope`、`association_source` |

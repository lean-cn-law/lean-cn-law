---

## 城乡基层科普与农民科技服务

[科学技术普及法](https://most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/202412/t20241226_192778.html)第 26、27 条，2024 年 12 月 25 日修订，[自公布之日起施行](https://wap.miit.gov.cn/xwfb/szyw/art/2024/art_720e5629484043c3b96ffde00da75ccb.html)。缺口按同一主体在考察期内的工作核对。

模块和定理前缀为 `CnLaw.Semantics.Social.SciencePopularization.RuralAndUrbanOutreach`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第26条第1款 | 农村基层群众性自治组织协助当地政府依发展需要开展科普，围绕科学生产和文明健康生活，发挥相关组织机构作用，提升农民科学文化素质。 | `rural_gap_iff`、`rural_gap_excluded` |
| 第26条第1款 | 考察期内只涉及科学生产，不能补足文明健康生活方面的缺项。 | `production_alone` |
| 第26条第2款 | 农村经济组织、农业科研和技术推广机构、农民教育培训机构、农村专业技术协（学）会、科技特派员等均可分别进入判断。 | `provider_iff`、`provider_excluded` |
| 第26条第2款 | 科技特派员个人可以属于主体。未列名者是否符合其他适用依据仍须查证。 | `open_provider_list` |
| 第26条第2款 | 农民科技培训与农业科技服务分别核对。向农民科普还要结合先进适用技术推广和科技成果转化应用。 | `service_gap_iff`、`service_gap_excluded` |
| 第26条第2款 | 培训完成但服务缺失、服务待核、成果转化应用联系缺失，会分别影响判断。 | `training_without_service` |
| 第26条第1、2款 | 同一项目中，自治组织的协助缺口可排除，科技特派员仍可能缺少农民科技培训。 | `independent_roles` |
| 第27条 | 城市基层群众性自治组织协助当地政府利用本地资源、结合居民需要开展活动，完善社区综合服务设施科普功能，提高服务质量和水平。 | `urban_gap_iff`、`urban_gap_excluded` |
| 第27条 | 举办活动仍须另查设施科普功能和本地资源利用。 | `activity_without_facilities` |
| 第26、27条 | 核对三处引文的版本和条款位置。 | `outreach_sources` |

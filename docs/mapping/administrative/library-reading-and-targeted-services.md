---

## 公共图书馆法第 34 至 36 条的服务对象与设立主体

[公共图书馆法](https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202012/t20201204_905426.html)自 2018 年 1 月 1 日施行。采用 [2018 年 10 月 26 日修正文本](https://swj.beijing.gov.cn/swdt/tzgg/201912/t20191218_1276859.html)。逐馆、逐项核对缺口，不推断行政责任。

模块和定理前缀为 `CnLaw.Semantics.Administrative.PublicLibrary.ReadingAndTargetedServices`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第34条第1款 | 政府设立的公共图书馆须设置少儿阅览区域，依少儿特点配备专业人员，开展阅读指导和社会教育，并支持学校有关课外活动。 | `children_gap_iff`、`children_gap_excluded` |
| 第34条第1款 | 有条件的地区可以单独设立少年儿童图书馆。该许可不补足本馆缺少阅览区域的事实。 | `separate_permission_iff`、`no_substitution` |
| 第34条第1款 | 其他少儿服务齐备时，是否支持学校有关课外活动仍会影响结论。 | `school_support_matters` |
| 第34条第2款 | 政府设立的公共图书馆应考虑老年人、残疾人等群体的特点，积极创造条件，提供适合需要的文献信息、无障碍设施设备和服务等。 | `access_gap_iff`、`access_gap_excluded` |
| 第34条第2款 | 已有无障碍设施设备仍须查服务是否适合需要，证据不足时待核。 | `facilities_alone` |
| 第35条 | 政府设立的公共图书馆应根据自身条件，为国家机关制定法律、法规、政策或开展有关问题研究提供文献信息和相关咨询服务。 | `consultation_gap_iff`、`consultation_gap_excluded` |
| 第35条 | 国家机关仅开展有关问题研究也在范围内。咨询是否达到本馆条件下应有范围需要另查。 | `study_without_drafting` |
| 第36条 | 公共图书馆应开展推广全民阅读的活动。只有列举形式与其他适格活动均无时，才能确认完全欠缺活动。 | `promotion_gap_iff`、`promotion_gap_excluded` |
| 第36条 | 公共图书馆的设立主体不改变本项判断，读书交流或其他适格活动均能排除完全欠缺。 | `promotion_independent_of_founder`、`open_activity_list` |
| 第34条至第36条 | 核对五处引文的版本、条号与款次。 | `library_service_sources` |

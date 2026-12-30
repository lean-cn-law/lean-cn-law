## 妇女健康服务与女职工检查安排

[妇女权益保障法](https://gzca.miit.gov.cn/zwgk/zcwj/zcfg/art/2022/art_47b4c78a8f52484587e1b198c52fa909.html)第30、31条，2022年10月30日修订，依[主席令第一二二号](https://www.12371.cn/2022/10/30/ARTI1667123252677297.shtml)自2023年1月1日起施行。第31条第2款核对鼓励方向，其余各款判断所查工作有无缺口。

模块和定理前缀为 `CnLaw.Semantics.Social.WomenPersonalRights.HealthServicesAndExaminations`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第30条第1款 | 国家建立健全妇女健康服务体系，保障基本医疗卫生服务，并就常见病、多发病开展预防、筛查和诊疗。逐项判断缺口。 | `system_gap_iff`、`system_gap_excluded` |
| 第30条第2款 | 逐一核查经期、孕期、产期、哺乳期和更年期的健康知识普及、卫生保健、疾病防治与必要措施。 | `stage_gap_iff`、`stage_gap_excluded` |
| 第30条第2款 | 另查有需要的妇女是否得到心理健康服务支持。 | `mental_support_gap_iff`、`mental_support_gap_excluded` |
| 第30条 | 检验五期以外的支持需要、更年期疾病防治缺口和筛查缺项，并核对两款出处。 | `needs_beyond_stages`、`state_sources` |
| 第31条第1款 | 县级以上地方人民政府设立妇幼保健机构、提供保健和常见病防治服务，三项分别核查。 | `local_gap_iff`、`local_gap_excluded` |
| 第31条第2款 | 社会力量依法参与并提供符合不同需求的安全用品或服务。举例说明志愿服务无须同时捐赠。 | `project_iff`、`project_excluded`、`volunteering_without_donation` |
| 第31条第3款 | 按期为本单位女职工安排妇科疾病和乳腺疾病检查。有特殊需要时另查其他相应检查，无此需要时其他项目安排不影响结果。 | `exam_gap_iff`、`exam_gap_excluded`、`no_extra_item` |
| 第31条 | 地方服务齐全仍可缺少单位安排，另测周期或需要待核，并核对三款出处。 | `services_do_not_replace_exams`、`provision_sources` |

---

## 受教育者义务和身心健康保障

依据[教育部公布的教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)第 44 至 46 条，采用 2021 年 4 月 29 日第三次修正、[4 月 30 日起施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)的文本。[体育法第 32 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_857b9a2fc0e040c691f6f03eaac18644.html)另定学校体育场地、设施和器材的配置、检查、维护和更新要求。[未成年人学校保护规定第 2、17 条](https://hudong.moe.gov.cn/jyb_xxgk/xxgk/zhengce/guizhang/202112/t20211206_584982.html)规定了适用范围以及实施教育惩戒或处分时的程序要求。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.StudentDutiesAndHealth`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第44条第1款第1项 | 受教育者未遵守适用的法律或法规，逐项核对。 | `law_gap` |
| 第44条第1款第2项 | 分别核对学生行为规范、尊敬师长、良好思想品德和行为习惯。 | `conduct_gap` |
| 第44条第1款第3项 | 努力学习和完成规定任务分开查。未完成自选任务本身不构成本项缺口。 | `study_gap`、`optional_task` |
| 第44条第1款第4项 | 须核对所在学校或其他教育机构的关系及其管理制度是否适用。 | `local_rule_gap`、`other_institution` |
| 第45条 | 教育、体育、卫生行政部门与学校及其他教育机构均为职责主体。 | `health_actors` |
| 第45条 | 完善体育和卫生保健设施与保护身体和心理健康分别核对。 | `facility_gap`、`protection_gap`、`facilities_do_not_replace_protection` |
| 第44、45条 | 未完成规定的学习任务不能免除学校的健康保护职责。 | `independent_obligations` |
| 第46条 | 国家机关、军队、企业事业组织、社会团体及其他社会组织和个人依法为儿童、少年、青年学生的身心健康成长创造良好社会环境。 | `environment_scope`、`environment_gap` |
| 第46、45条 | 个人可以负社会环境职责，不能仅凭这一身份推定承担校内设施职责。 | `individual_responsibility` |
| 第44、45、46条 | 分别绑定受教育者义务的引领句、各项及健康保护法源。 | `student_sources` |

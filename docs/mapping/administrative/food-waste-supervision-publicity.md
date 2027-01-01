## 《反食品浪费法》第十七至二十一条、第二十三条：监督检查、社会共治与宣传教育（专题批次）

《中华人民共和国反食品浪费法》（cn_04_074，2021-04-29 通过并施行）本批按专题覆盖第 17 条监督检查与约谈整改、第 18 条机关食堂评估通报、第 19 条行业协会自律监测与消费者协会教育、第 20 条文明创建宣传教育、第 21 条学校教育管理与监督、第 23 条食品捐赠对接与鼓励。

模块 `CnLaw.Semantics.Administrative.FoodWaste.SupervisionAndPublicity`，命名空间 `CnLaw.Semantics.FoodWaste.SupervisionAndPublicity`。与既有模块及第 1–16 条批次不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第17条（两款） | 建立监督检查机制并督促整改；严重浪费时约谈（授权）及被约谈后立即整改（条件规范） → 各款要求成立。 | `art17_mechanism_iff`, `art17_talk_iff`, `art17_rectify_iff` |
| 第18条 | 建立机关食堂评估通报制度 ∧ 纳入公共机构节约能源资源考核 ∧ 纳入节约型机关创建 → 第18条要求成立。 | `art18_iff`, `art18_negated_iff`, `art18_edges` |
| 第19条（三款） | 行业协会自律/团体标准/宣传引导四项 ∧ 监测评估年度公布支持监督三项 ∧ 消费者协会教育引导两项 → 各款要求成立。 | `art19_self_discipline_iff`, `art19_monitoring_iff`, `art19_consumer_iff` |
| 第20条（两款） | 各单位五项文明创建宣传教育任务 ∧ 县级以上政府持续宣传教育及全国粮食安全宣传周 → 各款要求成立。 | `art20_units_iff`, `art20_governments_iff` |
| 第21条（三款） | 教育行政部门指导督促 ∧ 学校国情教育/内容融入/专题活动/习惯培养四项 ∧ 学校监督检查机制与奖惩措施 → 各款要求成立。 | `art21_education_iff`, `art21_school_content_iff`, `art21_school_mechanism_iff` |
| 第23条（两款） | 捐赠需求对接引导接收分发三项 ∧ 鼓励社会力量参与与网络平台搭建服务两项 → 各款要求成立。 | `art23_donation_iff`, `art23_encouragement_iff` |

**排除项。** 第 22 条媒体责任主干已有模型，不重复；第 24–27、31–32 条留待下一专题批次。各项监督检查、约谈整改、评估通报、自律监测、宣传教育及捐赠认定由外部事实或有权解释核定；第 17 条第 2 款含授权性规范与条件规范。

**适用说明。** 本批 14 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；第 17 条第 2 款分别以约谈条件规范和整改条件规范处理。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.FoodWaste.SupervisionAndPublicity`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/SupervisionAndPublicity.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_074/articles/第017、018、019、020、021、023条.md`；全国覆盖登记见 [`data/semantic_coverage/food-waste-supervision-publicity.json`](../../../data/semantic_coverage/food-waste-supervision-publicity.json)。

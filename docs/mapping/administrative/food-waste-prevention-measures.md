## 《反食品浪费法》第七条、第九条、第十一条至第十六条：防止食品浪费主体措施与标准（专题批次）

《中华人民共和国反食品浪费法》（cn_04_074，2021-04-29 通过并施行）本批按专题覆盖餐饮服务经营者、学校、旅游经营者、零售食品经营者、活动组织与家庭个人、粮食加工标准及保质期等防止食品浪费措施（第 7、9、11–16 条）。

模块 `CnLaw.Semantics.Administrative.FoodWaste.PreventionMeasures`，命名空间 `CnLaw.Semantics.FoodWaste.PreventionMeasures`。与既有 `Enforcement`、`MediaDuties` 模块及第 1–6 条批次不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条（五款） | 五项经营者措施 ∧ 禁止诱导误导超量点餐 ∧ 菜单信息提示餐具打包 ∧ 奖励收费明示 ∧ 信息化科学管理 分别合取成立 → 各款要求成立。 | `art7_measures_iff`、`art7_no_inducement_iff`、`art7_menu_info_iff`、`art7_reward_charge_iff`、`art7_digital_iff` |
| 第9条（两款） | 学校监测评估、食堂管理、校外供餐引进退出择优四项 ∧ 食堂精细化管理、供餐配餐、规格口味意见、质量四项 → 各款要求成立。 | `art9_school_iff`, `art9_canteen_iff` |
| 第11条 | 引导文明健康用餐 ∧ 合理安排团队用餐提醒适量点餐取餐 ∧ 质量标准评定纳入 → 第11条要求成立。 | `art11_tourism_iff` |
| 第12条 | 加强日常检查 ∧ 临近保质期食品分类管理特别标示或集中陈列 → 第12条要求成立。 | `art12_retail_iff` |
| 第13条（两款） | 反铺张浪费鼓励节俭氛围 ∧ 婚丧嫁娶等用餐适度备餐点餐文明健康（条件规范） → 各款要求成立。 | `art13_governments_iff`, `art13_dining_iff` |
| 第14条（两款） | 个人消费理念与合理点餐取餐 ∧ 家庭良好习惯与按需采购储存制作 → 各款要求成立。 | `art14_individual_iff`, `art14_family_iff` |
| 第15条（两款） | 国家标准技术推广适度加工降低损耗 ∧ 经营者改善储运加工提高利用率避免过度加工 → 各款要求成立。 | `art15_state_iff`, `art15_operator_iff` |
| 第16条（两款） | 标准制定修改重要考虑防止浪费与食品安全前提下最大程度防止 ∧ 保质期科学合理显著标注易辨识 → 各款要求成立。 | `art16_standards_iff`, `art16_shelf_life_iff` |

**排除项。** 第 8 条单位食堂、第 10 条外卖平台、第 22 条媒体责任主干已有模型，不重复；第 17 条以后留待后续专题批次。各项措施、职责及标准认定由外部事实或有权解释核定；第 7 条第 3–5 款及第 13 条第 2 款含授权性/条件性规范，具体见 `scopeNote`。

**适用说明。** 本批 17 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；第 13 条第 2 款条件规范采用 `condition.not.or consequence`。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.FoodWaste.PreventionMeasures`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/PreventionMeasures.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 依赖仅 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_074/articles/第007、009、011、012、013、014、015、016条.md`；全国覆盖登记见 [`data/semantic_coverage/food-waste-prevention-measures.json`](../../../data/semantic_coverage/food-waste-prevention-measures.json)。

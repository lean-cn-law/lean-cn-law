# 监督检查、社会共治与宣传教育（第17–21、23条）：反食品浪费法专题批次

[English](../../en/topics/administrative/food-waste-supervision-publicity.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/FoodWaste/SupervisionAndPublicity.lean) · [映射分片](../../mapping/administrative/food-waste-supervision-publicity.md)

《反食品浪费法》专题批次覆盖监督检查与约谈整改、机关食堂评估、行业协会与消费者协会、文明创建宣传、学校教育及食品捐赠。

## 法源与范围

- 《中华人民共和国反食品浪费法》（cn_04_074，2021-04-29 通过并施行）。
- 与既有模块及前两批次不重复；本批覆盖 6 条、14 个模型。
- 排除：第 22 条主干已有模型；第 24–27、31–32 条留待下一批次。

## 模型核到的边界

- **第17条**：建立监督检查机制、督促整改；严重浪费时约谈（授权）及被约谈后立即整改（条件规范）。
- **第18条**：机关食堂评估通报制度、纳入公共机构节约能源资源考核、纳入节约型机关创建。
- **第19条**：行业协会自律、团体标准、宣传引导、监测评估年度公布支持监督；消费者协会教育引导。
- **第20条**：各单位文明创建测评公约规范、宣传教育科普、光盘行动、饮食文化；县级以上政府持续宣传教育、全国粮食安全宣传周。
- **第21条**：教育行政部门指导督促；学校国情教育、教学融入、专题活动、习惯培养、监督机制与奖惩。
- **第23条**：捐赠需求对接、引导捐赠、及时接收分发；鼓励社会力量、网络平台搭建。

## 算例与边界

- 各合取模型所列事项全部成立时成立；任一项否定时否定；任一项未定时未定。
- 第17条第2款两个条件规范：严重浪费不成立或未被约谈视为未触发而成立；条件成立且后果成立时成立；条件成立而后果否定时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **第17条“约谈”**：约谈主体、程序及不整改后果。
2. **第19条行业协会监测评估**：数据来源、口径及年度公布责任。
3. **第21条学校奖惩措施**：奖惩权限及学生权益保护。
4. **第23条食品捐赠**：食品安全责任分配与捐赠食品范围。

## 范围与验证

- 模型证明的是第17–21、23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.FoodWaste.SupervisionAndPublicity`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 14 个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/SupervisionAndPublicity.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 总则与职责（第1–6条）：反食品浪费法按章批次

[English](../../en/topics/administrative/food-waste-general-provisions.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/FoodWaste/GeneralProvisions.lean) · [映射分片](../../mapping/administrative/food-waste-general-provisions.md)

《反食品浪费法》第1–6条按章/专题合批：立法目的、食品与浪费定义、节约原则倡导、政府与国务院部门职责、公务活动用餐规范。

## 法源与范围

- 《中华人民共和国反食品浪费法》（cn_04_074，2021-04-29 通过并施行）。
- 与既有 `Enforcement`、`MediaDuties` 模块不重复；本条批覆盖第 1–6 条共 6 条、15 个模型。
- 未纳入：第 7 条及以后条文，后续专题批次处理。

## 模型核到的边界

- **第1条**：防止食品浪费、保障国家粮食安全、弘扬传统美德、践行核心价值观、节约资源、保护环境、促进可持续发展、根据宪法制定。
- **第2条**：食品定义两款；食品浪费定义两款。
- **第3条**：厉行节约反对浪费；四项原则与可行合理措施；文明健康消费方式与绿色低碳生活方式。
- **第4条**：各级政府六项任务；县级以上地方政府年度公布、提出措施、持续推动。
- **第5条**：发展改革、商务、市场监管、粮食和物资储备及有关部门五款职责。
- **第6条**：机关等单位细化公务活动用餐规范、加强管理、带头节约反对浪费；公务活动用餐节俭安排且不超过规定标准（条件规范）。

## 算例与边界

- 各合取模型所列事项全部成立时成立；任一项否定时否定；任一项未定时未定。
- 第6条第2款条件规范：无需安排用餐视为未触发而成立；需要用餐且节俭安排且不超过标准时成立；超过标准或未节俭安排时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **第2条第2款“功能目的合理利用”**：面包、临期食品等具体情形判断。
2. **第3条四项原则**：拆分或整体认定的方式及权重。
3. **第5条部门职责**：部门间职责交叉与协调。
4. **第6条第2款“规定标准”**：公务接待用餐标准依据及超标认定。

## 范围与验证

- 模型证明的是第1–6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.FoodWaste.GeneralProvisions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 15 个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FoodWaste/GeneralProvisions.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

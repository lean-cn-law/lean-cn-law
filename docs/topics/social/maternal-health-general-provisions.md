# 母婴保健法总则（第1–6条）：章批次

[English](../../en/topics/social/maternal-health-general-provisions.md) · [Lean 模型](../../../CnLaw/Semantics/Social/MaternalInfantHealth/GeneralProvisions.lean) · [映射分片](../../mapping/social/maternal-health-general-provisions.md)

《母婴保健法》第一章总则按章合批覆盖第1至6条，共9个模型，包括立法目的、国家发展母婴保健事业与边远贫困地区扶持、各级政府领导与规划纳入、国务院卫生行政部门及其他部门职责、鼓励支持教育科研与奖励。

## 法源与范围

- 《中华人民共和国母婴保健法》（cn_06_011，2017-11-04 第二次修正，2017-11-05 施行）。
- 与既有 `MaternalInfantHealth.*` 及在途第21、24条 PR 不重复；本批覆盖 6 条、9 个模型。
- 未纳入：第7–39条中未覆盖的第12、13、15、34–36、38、39条留待后续批次；第21、24条已有在途 PR。

## 模型核到的边界

- **第1条**：保障母亲和婴儿健康、提高出生人口素质、根据宪法三项目的。
- **第2条**：国家发展母婴保健事业、提供必要条件和物质帮助、使母婴获得医疗保健服务；扶持边远贫困地区。
- **第3条**：各级政府领导母婴保健工作；纳入国民经济和社会发展计划。
- **第4条**：国务院卫生行政部门主管、分级分类指导、监督管理；其他有关部门配合。
- **第5条**：鼓励支持教育科研、推广先进实用技术、普及科学知识。
- **第6条**：工作显著成绩或科研显著成果给予奖励。

## 算例与边界

- 合取模型各项全部成立时成立；任一项否定时否定；任一项未定时未定。
- 条件模型在主体或前提否定时视为未触发（成立），主体成立而义务未履行时否定，事实未定时未定。

## 待法学复核的问题

1. **第2条第2款“边远贫困地区”**：认定标准与扶持措施。
2. **第4条“分级分类指导原则”**：分级分类标准与监督管理方式。
3. **第4条第2款“各自职责范围内”**：国务院其他部门职责边界。
4. **第6条“显著成绩”“显著成果”**：奖励条件、主体与程序。

## 范围与验证

- 模型证明的是第1–6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.MaternalInfantHealth.GeneralProvisions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 9 个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`）。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/MaternalInfantHealth/GeneralProvisions.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

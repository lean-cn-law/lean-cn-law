# 总则与公务用枪配备（第1、2、3、5条）：枪支管理法第一章批次

[English](../../en/topics/administrative/firearms-general-provisions.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/FirearmsControl/GeneralProvisions.lean) · [映射分片](../../mapping/administrative/firearms-general-provisions.md)

《枪支管理法》第一章第 1、2、3、5 条按章合批：立法目的、适用范围、严格管制与检举保护、公务用枪配备。

## 法源与范围

- 《中华人民共和国枪支管理法》（cn_04_030，2015-04-24 修正并施行）。
- 与既有 `FirearmsControl.*` 模块不重复；本批覆盖第一章 4 条、8 个模型。
- 未纳入：第 16–18、21、22、24、39–42、45–50 条留待后续批次。

## 模型核到的边界

- **第1条**：加强枪支管理、维护社会治安秩序、保障公共安全。
- **第2条**：中国境内枪支管理适用本法；军队武警民兵装备枪支另有规定适用有关规定。
- **第3条**：严格管制与禁止违法持有制造买卖运输出租出借；严厉惩处违法犯罪、检举义务、保护检举人奖励有功人员。
- **第5条**：列举执法司法人员及重要单位专职守护押运人员确有必要使用枪支时可配备公务用枪（条件规范）；具体办法由国务院公安部门会同有关机关按严格控制原则制定并报国务院批准。

## 算例与边界

- 合取模型所列事项全部成立时成立；任一项否定时否定；任一项未定时未定。
- 第5条第1、2款条件规范：任一前提不成立视为未触发而成立；前提成立且可配备时成立；前提成立而否定可配备时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **第5条第1款“劳动教养机关”**：2013 年劳教制度废止后的主体衔接。
2. **第5条第1、2款“确有必要”**：认定主体与标准。
3. **第5条第3款“严格控制原则”**：具体办法的制定与批准程序。

## 范围与验证

- 模型证明的是第1、2、3、5条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.FirearmsControl.GeneralProvisions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 8 个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/GeneralProvisions.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

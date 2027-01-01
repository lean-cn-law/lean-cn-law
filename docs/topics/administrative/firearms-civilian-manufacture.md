# 民用枪支制造、配售与使用管理（第16、17、18、21、22、24条）：枪支管理法专题批次

[English](../../en/topics/administrative/firearms-civilian-manufacture.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/FirearmsControl/CivilianFirearms.lean) · [映射分片](../../mapping/administrative/firearms-civilian-manufacture.md)

《枪支管理法》专题批次覆盖民用枪支限额管理、制造配售约束、技术标准标识与封闭管理、研制定型、仿真枪禁止及使用人员要求。

## 法源与范围

- 《中华人民共和国枪支管理法》（cn_04_030，2015-04-24 修正并施行）。
- 与既有 `FirearmsControl.*` 模块及第一章批次不重复；本批覆盖 6 条、9 个模型。
- 未纳入：第 39–42、45–50 条留待后续批次。

## 模型核到的边界

- **第16条**：制造配售限额管理；制造年度限额由国务院林业体育等部门和省级公安提出、国务院公安部门确定并统一编制序号下达；配售年度限额由提出、确定并下达。
- **第17条**：不超限额制造、全部交指定配售企业、不得自行销售、限额内配售指定企业枪支。
- **第18条**：严格按国家技术标准、不改性能结构、铸印厂名枪种代码统一序号、不得制造无号重号假号；封闭式管理、安全措施、防丢失。
- **第21条**：国务院有关业务主管部门会同公安部门组织实施研制和定型。
- **第22条**：禁止制造、销售仿真枪。
- **第24条**：使用人员掌握性能、遵守规定、合法安全使用；公务用枪人员专门培训。

## 算例与边界

- 各合取模型所列事项全部成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第16条限额确定程序**：限额调整及公开机制。
2. **第18条“技术标准”**：具体国家标准及序号编制规则。
3. **第22条“仿真枪”**：与枪支认定标准、玩具枪界限。
4. **第24条“专门培训”**：培训主体、内容与考核。

## 范围与验证

- 模型证明的是第16、17、18、21、22、24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.FirearmsControl.CivilianFirearms`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 9 个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/CivilianFirearms.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

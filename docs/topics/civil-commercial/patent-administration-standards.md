# 专利行政部门服务标准与保密责任：专利法第21条

[English](../../en/topics/civil-commercial/patent-administration-standards.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministrationStandards.lean) · [映射分片](../../mapping/civil-commercial/patent-administration-standards.md)

《专利法》第21条分三款规定专利行政部门的处理申请标准、专利信息公共服务及公布公告前保密责任。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：各项要求履行及保密主体、保密内容的具体认定。

## 模型核到的边界

- **第21条第1款**：客观 ∧ 公正 ∧ 准确 ∧ 及时 ∧ 依法处理专利申请和请求。
- **第21条第2款**：加强公共服务体系建设 ∧ 完整准确及时发布专利信息 ∧ 提供专利基础数据 ∧ 定期出版专利公报 ∧ 促进传播与利用。
- **第21条第3款**：申请公布或公告前，工作人员及有关人员对内容负保密责任。

## 算例与边界

- 第1、2款各五项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第3款公布或公告后视为未触发而成立；公布前且负保密责任时成立；公布前未负保密责任时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“客观、公正、准确、及时”**：四项要求是否均可独立审查及其判断标准。
2. **“工作人员及有关人员”**：是否包括外部专家、审查辅助人员等。
3. **“公布或者公告前”**：公布与公告的时间界限及期间起算。

## 范围与验证

- 模型证明的是第21条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministrationStandards`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministrationStandards.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

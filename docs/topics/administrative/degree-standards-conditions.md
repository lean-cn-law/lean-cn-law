# 学位授予标准、条件与评价（第11、17、18、22条）：学位法专题批次

[English](../../en/topics/administrative/degree-standards-conditions.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Degree/StandardsAndConditions.lean) · [映射分片](../../mapping/administrative/degree-standards-conditions.md)

《学位法》专题批次覆盖学位评定委员会事项公布、学科与学位点布局、学位申请人要求及授予条件、具体标准制定公布。

## 法源与范围

- 《中华人民共和国学位法》（cn_04_079，2024-04-26 通过，2025-01-01 施行）。
- 与既有 `Degree.*` 模块及第一章批次不重复；本批覆盖 4 条、6 个模型。
- 未纳入：第 12–16、19–21 条主干已有覆盖；第 17 条第 2 款需要认定及第 18 条第 2 款第 19–21 条条件另核。

## 模型核到的边界

- **第11条**：组成人员、任期、职责分工、工作程序均由学位授予单位确定并公布。
- **第17条第1款**：优化布局 ∧ 加强基础、新兴、交叉学科建设。
- **第17条第2款**：基于国家重大等需要 ∧ 可另行规定学位授予点设置布局和授予条件程序（授权）。
- **第18条第1款**：拥护党的领导 ∧ 拥护社会主义制度 ∧ 遵守宪法法律学术道德规范。
- **第18条第2款**：在高校科研机构学习或国家规定方式教育 ∧ 达学业/学术/专业水平时，依第19–21条授予学位（条件规范）。
- **第22条**：制定各学科专业具体标准 ∧ 依第18–21条并结合本单位标准 ∧ 科学评价导向听取意见 ∧ 公布。

## 算例与边界

- 各合取模型所列事项全部成立时成立；任一项否定时否定；任一项未定时未定。
- 第18条第2款条件规范：任一条件不成立视为未触发而成立；条件成立且授予时成立；条件成立而未授予时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **第11条“等”事项**：学位授予单位确定并公布的其他事项范围。
2. **第17条第2款特别规定权**：与一般学位授予点设置程序的衔接。
3. **第22条“科学的评价导向”**：评价标准裁量与学术自由关系。

## 范围与验证

- 模型证明的是第11、17、18、22条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Degree.StandardsAndConditions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 6 个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/Degree/StandardsAndConditions.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

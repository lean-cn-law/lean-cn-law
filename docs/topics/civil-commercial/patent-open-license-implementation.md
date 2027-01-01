# 开放许可的实施、年费减免与许可类型限制：专利法第51条

[English](../../en/topics/civil-commercial/patent-open-license-implementation.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseImplementation.lean) · [映射分片](../../mapping/civil-commercial/patent-open-license-implementation.md)

《专利法》第51条分三款规定开放许可实施的通知缴费、年费减免及普通许可与独占排他许可限制。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `PatentOpenLicense`、`PatentOpenLicenseDeclarations` 等模块不重复。
- 未纳入：意向、书面通知、许可费支付、年费减免及许可类型的具体认定。

## 模型核到的边界

- **第51条第1款**：有意愿实施开放许可专利时，须书面通知 ∧ 按公告方式标准支付许可费 ∧ 获得实施许可。
- **第51条第2款**：开放许可实施期间，对专利权人缴纳年费相应减免。
- **第51条第3款**：可协商给予普通许可 ∧ 不得给予独占许可 ∧ 不得给予排他许可。

## 算例与边界

- 第1、2款：条件不成立视为未触发而成立；条件成立且后果成立时成立；条件成立而后果否定时否定；未定按强克莱尼语义传播。
- 第3款：三项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“即获得专利实施许可”**：是否需专利权人确认或登记。
2. **第2款年费减免幅度**：减免期限与比例是否由部门规章确定。
3. **第3款“普通许可”**：开放许可下普通许可是否需备案。

## 范围与验证

- 模型证明的是第51条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseImplementation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseImplementation.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 排放量与分贝数的计算方法和顺序：环境保护税法第10条

[English](../../en/topics/economic/environmental-tax-calculation-methods.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCalculationMethods.lean) · [映射分片](../../mapping/economic/environmental-tax-calculation-methods.md)

《环境保护税法》第10条规定排放量与噪声分贝数的四类计算方法及顺序：自动监测、监测机构监测、排污系数与物料衡算、省级抽样测算核定。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：各项条件、监测数据、排污系数、物料衡算及抽样测算结果的认定。

## 模型核到的边界

- **第10条**：安装自动监测设备→按自动监测数据 ∧ 未安装→按监测机构数据 ∧ 不具备监测条件→按排污系数物料衡算 ∧ 不能按前三项→按省级抽样测算核定计算。

## 算例与边界

- 各条件规范全部满足时成立；任一条件成立而对应方法否定时否定；条件不成立视为该项未触发；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“安装使用符合国家规定和监测规范的污染物自动监测设备”**：设备合规标准与不达标时的处理。
2. **“不能按照本条第一项至第三项规定的方法计算”**：由谁认定及认定程序。

## 范围与验证

- 模型证明的是第10条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxCalculationMethods`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxCalculationMethods.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

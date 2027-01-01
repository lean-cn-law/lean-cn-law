# 专利开放许可声明与撤回：专利法第50条

[English](../../en/topics/civil-commercial/patent-open-license-declarations.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseDeclarations.lean) · [映射分片](../../mapping/civil-commercial/patent-open-license-declarations.md)

《专利法》第50条分两款规定开放许可声明与公告、评价报告及撤回程序与效力。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `PatentOpenLicense`（期限/公告日期计算）等模块不重复。
- 未纳入：书面声明、许可费支付方式标准、公告及评价报告的具体认定。

## 模型核到的边界

- **第50条第1款前段**：专利人书面声明自愿许可并明确许可费支付方式标准时，专利行政部门公告并实行开放许可。
- **第50条第1款后段**：就实用新型、外观设计提出开放许可声明的，应提供专利权评价报告。
- **第50条第2款**：撤回开放许可声明的，须书面提出、由专利行政部门公告且不影响在先开放许可。

## 算例与边界

- 各条件规范：条件不成立视为未触发而成立；条件成立且后果均成立时成立；条件成立而任一后果否定时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **第1款“明确许可使用费支付方式、标准”**：能否授权国务院专利行政部门确定或由双方另行协商。
2. **第2款“不影响在先给予的开放许可的效力”**：撤回前已成立许可的存续范围及公示效力。

## 范围与验证

- 模型证明的是第50条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentOpenLicenseDeclarations`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentOpenLicenseDeclarations.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

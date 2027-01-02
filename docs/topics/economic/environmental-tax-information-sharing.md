# 涉税信息共享与工作配合：环境保护税法第15条

[English](../../en/topics/economic/environmental-tax-information-sharing.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxInformationSharing.lean) · [映射分片](../../mapping/economic/environmental-tax-information-sharing.md)

《环境保护税法》第15条分三款规定涉税信息共享平台和工作配合机制、生态环境主管部门向税务机关交送信息、税务机关向生态环境主管部门交送信息。

## 法源与范围

- 《中华人民共和国环境保护税法》（cn_05_049，2025-10-28 修正并施行文本）。
- 与既有 `EnvironmentalTaxDischarge` 等模块不重复。
- 未纳入：共享平台、协作机制、信息范围及“定期”频率认定。

## 模型核到的边界

- **第15条第1款**：建立涉税信息共享平台 ∧ 建立工作配合机制。
- **第15条第2款**：排污许可 ∧ 污染物排放数据 ∧ 环境违法信息 ∧ 受行政处罚信息 均定期交送税务机关。
- **第15条第3款**：纳税申报 ∧ 税款入库 ∧ 减免税额 ∧ 欠缴税款 ∧ 风险疑点 均定期交送生态环境主管部门。

## 算例与边界

- 各款所列信息全部定期交送时成立；任一类未交送时否定；任一类未定时未定。

## 待法学复核的问题

1. **“定期”**：具体频率是否由部门规章或地方规定确定。
2. **信息共享与个人信息、商业秘密保护**：涉税信息共享范围与数据安全法衔接。

## 范围与验证

- 模型证明的是第15条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxInformationSharing`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/Taxation/EnvironmentalTaxInformationSharing.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

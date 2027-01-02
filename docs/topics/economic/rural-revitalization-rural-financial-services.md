# 农村金融服务体系：乡村振兴促进法第65条

[English](../../en/topics/economic/rural-revitalization-rural-financial-services.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/RuralFinancialServices.lean) · [映射分片](../../mapping/economic/rural-revitalization-rural-financial-services.md)

《乡村振兴促进法》第65条分四款规定农村金融服务体系、政策性金融机构、商业银行及农村中小金融机构的服务要求。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：各项任务履行情况及“多层次、广覆盖、可持续”“主要”等概念解释。

## 模型核到的边界

- **第65条第1款**：建立多层次广覆盖可持续农村金融服务体系 ∧ 完善考核评估机制 ∧ 促进农村普惠金融发展 ∧ 鼓励金融机构依法配置更多资源到重点领域和薄弱环节。
- **第65条第2款**：政策性金融机构在业务范围内提供信贷支持和其他金融服务 ∧ 加大支持力度。
- **第65条第3款**：结合职能定位与业务优势 ∧ 创新金融产品和服务模式 ∧ 扩大基础金融服务覆盖面 ∧ 增加对农民和农业经营主体信贷规模 ∧ 提供乡村振兴金融服务。
- **第65条第4款**：主要服务本地农业农村农民 ∧ 当年新增可贷资金主要用于当地农业农村发展。

## 算例与边界

- 第1款四项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款两项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第3款五项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第4款两项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“多层次、广覆盖、可持续”**：三项是否作为农村金融服务体系独立要件。
2. **第2款“在业务范围内”**：范围限制是否构成义务前提。
3. **第4款“主要”**：服务对象与新增可贷资金投向的比例标准。

## 范围与验证

- 模型证明的是第65条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.RuralFinancialServices`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/RuralFinancialServices.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

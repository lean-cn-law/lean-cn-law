# 失职造成珍贵文物损毁、流失罪：刑法第419条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-precious-relics-loss-negligence.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PreciousRelicsLossNegligenceCrime.lean) · [映射分片](../../mapping/criminal/criminal-precious-relics-loss-negligence.md)

《刑法》第419条规定：国家机关工作人员严重不负责任，造成珍贵文物损毁或者流失，后果严重的，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百一十九条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“国家机关工作人员”“严重不负责任”“珍贵文物”“损毁”“流失”“后果严重”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第419条（构成要件）**：国家机关工作人员严重不负责任 ∧ （造成珍贵文物损毁 ∨ 造成珍贵文物流失） ∧ 后果严重 → 构成要件成立。
- **第419条有期徒刑幅度**：三年以下 = 6–36 个月（拘役不在本模型）。

## 算例与边界

- 合取 + 择一：严重不负责任与后果严重均成立时，损毁与流失至少一项成立 → 成立；严重不负责任或后果严重否定，或损毁与流失均否定 → 否定；严重不负责任与后果严重均成立时，一种后果未定且另一种成立 → 成立，一种后果未定且另一种否定 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“珍贵文物”**：范围与分级。
2. **“严重不负责任”**：认定标准。
3. **“损毁”“流失”**：行为形态与结果认定。
4. **“后果严重”**：认定标准。
5. **与玩忽职守罪等的竞合**：留待法学复核。

## 范围与验证

- 模型证明的是第419条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PreciousRelicsLossNegligenceCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PreciousRelicsLossNegligenceCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

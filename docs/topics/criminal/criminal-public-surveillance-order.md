# 管制的期限、禁止令与社区矫正：刑法第38条

[English](../../en/topics/criminal/criminal-public-surveillance-order.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceOrderCrime.lean) · [映射分片](../../mapping/criminal/criminal-public-surveillance-order.md)

《刑法》第38条规定：管制的期限，为三个月以上二年以下。判处管制，可以根据犯罪情况，同时禁止犯罪分子在执行期间从事特定活动，进入特定区域、场所，接触特定的人。对判处管制的犯罪分子，依法实行社区矫正。违反第二款规定的禁止令的，由公安机关依照《中华人民共和国治安管理处罚法》的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十八条；辅助法源为第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“根据犯罪情况”“从事特定活动，进入特定区域、场所，接触特定的人”“违反第二款规定的禁止令”的认定，执行机关的分工，与治安管理处罚法的具体衔接。

## 模型核到的边界

- **第38条第一款（管制期限）**：3 至 24 个月（三个月以上二年以下，含本数）。
- **第38条第二款（禁止令）**：判处管制 ∧ 根据犯罪情况 → 可以同时禁止从事特定活动，进入特定区域、场所，接触特定的人。
- **第38条第三款（社区矫正）**：对判处管制的犯罪分子 → 依法实行社区矫正。
- **第38条第四款（违反禁止令的处罚）**：违反第二款规定的禁止令 → 由公安机关依照《中华人民共和国治安管理处罚法》的规定处罚。

## 算例与边界

- 期限边界：2 个月否定、3 与 24 个月成立、25 个月否定。
- 第二款二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。

## 待法学复核的问题

1. **“根据犯罪情况”**：禁止令裁量的标准。
2. **禁止内容与期限**：具体范围。
3. **“违反第二款规定的禁止令”**：认定与治安处罚衔接。
4. **社区矫正的具体实施**：留待法学复核。

## 范围与验证

- 模型证明的是第38条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceOrderCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceOrderCrime.lean --check-downstream`：生成 23 个候选（23 有效、0 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

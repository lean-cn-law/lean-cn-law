# 妨害兴奋剂管理罪：刑法第355条之一

[English](../../en/topics/criminal/criminal-doping-interference.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/DopingInterferenceCrime.lean) · [映射分片](../../mapping/criminal/criminal-doping-interference.md)

《刑法》第355条之一规定：引诱、教唆、欺骗运动员使用兴奋剂参加国内、国际重大体育竞赛，或者明知运动员参加上述竞赛而向其提供兴奋剂，情节严重的，处三年以下有期徒刑或者拘役，并处罚金。组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛的，依照前款的规定从重处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百五十五条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“兴奋剂”“国内、国际重大体育竞赛”“引诱、教唆、欺骗”“明知”“情节严重”“组织、强迫”的认定与从重处罚的具体幅度，拘役。

## 模型核到的边界

- **第355条之一第一款（构成要件）**：（引诱、教唆、欺骗 ∨ 明知提供兴奋剂） ∧ 情节严重 → 构成要件成立。
- **第355条之一第一款有期徒刑幅度**：三年以下 = 6–36 个月。
- **第355条之一第二款（从重）**：组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛 → 依照前款的规定从重处罚。

## 算例与边界

- 两情形择一 ∧ 情节严重；月数边界 5/6/36/37。

## 待法学复核的问题

1. **“兴奋剂”**：目录与范围。
2. **“国内、国际重大体育竞赛”**：范围。
3. **“情节严重”**：认定标准。
4. **“组织、强迫”与从重幅度**：留待法学复核。

## 范围与验证

- 模型证明的是第355条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DopingInterferenceCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.DopingInterferenceCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

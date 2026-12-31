# 在矫正期间年满十八周岁继续按未成年人规定执行：社区矫正法第58条

[English](../../en/topics/procedural/community-corrections-age-eighteen-continuation.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/AgeEighteenContinuation.lean) · [映射分片](../../mapping/procedural/community-corrections-age-eighteen-continuation.md)

《社区矫正法》第58条规定：未成年社区矫正对象在社区矫正期间年满十八周岁的，继续按照未成年人社区矫正有关规定执行。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：周岁计算与“未成年人社区矫正有关规定”的具体条款。

## 模型核到的边界

- **第58条**：在社区矫正期间年满十八周岁 ∧ 继续按照未成年人社区矫正有关规定执行。
- **第58条（阈值）**：年龄 ≥ 18 成立；< 18 否定（边界 17/18）。

## 算例与边界

- 年龄边界：17 否定、18 成立。

## 待法学复核的问题

1. **“在社区矫正期间年满十八周岁”**：计算。
2. **“未成年人社区矫正有关规定”**：范围与持续适用。

## 范围与验证

- 模型证明的是第58条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation.lean --check-downstream`：生成 11 个候选（11 有效、0 无效），拦截 11/11，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

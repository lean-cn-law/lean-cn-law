# 居民委员会、村民委员会引导志愿者和社区群众开展教育帮扶：社区矫正法第38条

[English](../../en/topics/procedural/community-corrections-community-support.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/CommunitySupport.lean) · [映射分片](../../mapping/procedural/community-corrections-community-support.md)

《社区矫正法》第38条规定：居民委员会、村民委员会可以引导志愿者和社区群众，利用社区资源，采取多种形式，对有特殊困难的社区矫正对象进行必要的教育帮扶。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“志愿者和社区群众”“社区资源”“多种形式”“有特殊困难的社区矫正对象”“必要的教育帮扶”的认定。

## 模型核到的边界

- **第38条**：居委会、村委会 ∧ 引导志愿者和社区群众 ∧ 利用社区资源 ∧ 多种形式 ∧ 对特殊困难对象教育帮扶。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“有特殊困难”**：标准。
2. **“必要的教育帮扶”**：形式。
3. **“社区资源”**：范围。

## 范围与验证

- 模型证明的是第38条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CommunitySupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CommunitySupport.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 社区矫正的终止：社区矫正法第45条

[English](../../en/topics/procedural/community-corrections-termination.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/Termination.lean) · [映射分片](../../mapping/procedural/community-corrections-termination.md)

《社区矫正法》第45条规定：社区矫正对象被裁定撤销缓刑、假释，被决定收监执行，或者社区矫正对象死亡的，社区矫正终止。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“撤销缓刑、假释”“收监执行”“死亡”的认定。

## 模型核到的边界

- **第45条**：被裁定撤销缓刑、假释 ∨ 被决定收监执行 ∨ 社区矫正对象死亡 → 终止事由成立。

## 算例与边界

- 三类事由择一：任一成立 → 成立；三类均否定 → 否定；有未定且无成立 → 未定。

## 待法学复核的问题

1. **“撤销缓刑、假释”**：与刑法、社区矫正法第46-48条的衔接。
2. **“收监执行”**：范围。
3. **“死亡”**：认定与程序。

## 范围与验证

- 模型证明的是第45条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Termination`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Termination.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

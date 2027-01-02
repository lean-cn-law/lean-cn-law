# 社区矫正工作原则与目标：社区矫正法第3条

[English](../../en/topics/procedural/community-corrections-work-principles.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/WorkPrinciples.lean) · [映射分片](../../mapping/procedural/community-corrections-work-principles.md)

《社区矫正法》第3条规定：社区矫正工作坚持监督管理与教育帮扶相结合，专门机关与社会力量相结合，采取分类管理、个别化矫正，有针对性地消除社区矫正对象可能重新犯罪的因素，帮助其成为守法公民。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“监督管理与教育帮扶”“专门机关与社会力量”“分类管理、个别化矫正”“可能重新犯罪的因素”“守法公民”的认定与具体实施。

## 模型核到的边界

- **第3条（工作原则与目标）**：五要件合取。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“专门机关与社会力量相结合”**：范围。
2. **“分类管理、个别化矫正”**：具体要求。
3. **“可能重新犯罪的因素”**：评估标准。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.WorkPrinciples`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.WorkPrinciples.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

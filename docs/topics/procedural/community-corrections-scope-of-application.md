# 社区矫正的适用对象与本法适用范围：社区矫正法第2条

[English](../../en/topics/procedural/community-corrections-scope-of-application.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/ScopeOfApplication.lean) · [映射分片](../../mapping/procedural/community-corrections-scope-of-application.md)

《社区矫正法》第2条规定：对被判处管制、宣告缓刑、假释和暂予监外执行的罪犯，依法实行社区矫正。对社区矫正对象的监督管理、教育帮扶等活动，适用本法。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections/Execution`、`RevocationReview` 模块不重复。
- 未纳入：“被判处管制、宣告缓刑、假释和暂予监外执行的罪犯”“社区矫正对象”“监督管理、教育帮扶等活动”的认定与具体实施。

## 模型核到的边界

- **第2条第一款（四类社区矫正对象）**：被判处管制 ∨ 宣告缓刑 ∨ 假释 ∨ 暂予监外执行的罪犯 → 依法实行社区矫正。
- **第2条第二款（本法适用范围）**：社区矫正对象 ∧ 监督管理、教育帮扶等活动 → 适用本法。

## 算例与边界

- 第一款四类择一：任一成立 → 成立；四类均否定 → 否定；有未定且无成立 → 未定。
- 第二款二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。

## 待法学复核的问题

1. **“被判处管制、宣告缓刑、假释和暂予监外执行的罪犯”**：四类对象的认定。
2. **“社区矫正对象”**：与刑法第38条、第76条、第85条的衔接。
3. **“监督管理、教育帮扶等活动”**：范围。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ScopeOfApplication`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ScopeOfApplication.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 逃跑对象的追捕与协助：社区矫正法第50条

[English](../../en/topics/procedural/community-corrections-escape-capture.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/EscapeCapture.lean) · [映射分片](../../mapping/procedural/community-corrections-escape-capture.md)

《社区矫正法》第50条规定：被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑的，由公安机关追捕，社区矫正机构、有关单位和个人予以协助。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“撤销缓刑、假释”“收监执行”“逃跑”“追捕”的认定。

## 模型核到的边界

- **第50条（追捕）**：对象逃跑 ∧ 由公安机关追捕。
- **第50条（协助）**：对象逃跑 ∧ 社区矫正机构、有关单位和个人予以协助。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“逃跑”**：认定。
2. **“追捕”**：程序。
3. **“有关单位和个人予以协助”**：范围。

## 范围与验证

- 模型证明的是第50条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EscapeCapture`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EscapeCapture.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

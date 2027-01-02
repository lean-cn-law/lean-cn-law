# 未成年对象复学、升学、就业平等权与反歧视：社区矫正法第57条

[English](../../en/topics/procedural/community-corrections-minor-equal-rights.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/MinorEqualRights.lean) · [映射分片](../../mapping/procedural/community-corrections-minor-equal-rights.md)

《社区矫正法》第57条规定：未成年社区矫正对象在复学、升学、就业等方面依法享有与其他未成年人同等的权利，任何单位和个人不得歧视。有歧视行为的，应当由教育、人力资源和社会保障等部门依法作出处理。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“复学、升学、就业等方面”“同等的权利”“歧视行为”“教育、人力资源和社会保障等部门”的认定。

## 模型核到的边界

- **第57条第一句**：在复学、升学、就业等方面 ∧ 享有同等权利 ∧ 不得歧视。
- **第57条第二句**：有歧视行为 ∧ 教育、人社等部门依法处理。

## 算例与边界

- 三要件、二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“歧视行为”**：认定。
2. **“同等的权利”**：范围。
3. **“教育、人力资源和社会保障等部门”**：职责分工。

## 范围与验证

- 模型证明的是第57条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorEqualRights`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorEqualRights.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

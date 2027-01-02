# 社区矫正工作队伍建设：社区矫正法第16条

[English](../../en/topics/procedural/community-corrections-team-building.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/TeamBuilding.lean) · [映射分片](../../mapping/procedural/community-corrections-team-building.md)

《社区矫正法》第16条规定：国家推进高素质的社区矫正工作队伍建设。社区矫正机构应当加强对社区矫正工作人员的管理、监督、培训和职业保障，不断提高社区矫正工作的规范化、专业化水平。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“高素质”“社区矫正工作队伍建设”“管理、监督、培训、职业保障”“规范化、专业化水平”的认定。

## 模型核到的边界

- **第16条第一句**：国家推进 ∧ 高素质 ∧ 社区矫正工作队伍建设。
- **第16条第二句**：加强管理 ∧ 监督 ∧ 培训 ∧ 职业保障 ∧ 不断提高规范化、专业化水平。

## 算例与边界

- 三要件与五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“高素质”**：标准。
2. **“管理、监督、培训、职业保障”**：具体要求。
3. **“规范化、专业化水平”**：衡量。

## 范围与验证

- 模型证明的是第16条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.TeamBuilding`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.TeamBuilding.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

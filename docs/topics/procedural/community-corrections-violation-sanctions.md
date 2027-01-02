# 违反监督管理规定的处罚与撤销缓刑、假释、收监处理：社区矫正法第59条

[English](../../en/topics/procedural/community-corrections-violation-sanctions.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/ViolationSanctions.lean) · [映射分片](../../mapping/procedural/community-corrections-violation-sanctions.md)

《社区矫正法》第59条规定：社区矫正对象在社区矫正期间有违反监督管理规定行为的，由公安机关依照《中华人民共和国治安管理处罚法》的规定给予处罚；具有撤销缓刑、假释或者暂予监外执行收监情形的，应当依法作出处理。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“违反监督管理规定行为”“治安管理处罚法的规定”“撤销缓刑、假释或者暂予监外执行收监情形”“依法作出处理”的认定。

## 模型核到的边界

- **第59条第一句**：违反监督管理规定 ∧ 公安机关依治安管理处罚法处罚。
- **第59条第二句**：具有撤销缓刑、假释或收监情形 ∧ 依法处理。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“违反监督管理规定行为”**：范围。
2. **“撤销缓刑、假释或者暂予监外执行收监情形”**：与第46-48条衔接。
3. **“依法作出处理”**：程序。

## 范围与验证

- 模型证明的是第59条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ViolationSanctions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ViolationSanctions.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

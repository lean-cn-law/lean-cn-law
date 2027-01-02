# 死亡报告与通知：社区矫正法第51条

[English](../../en/topics/procedural/community-corrections-death-report.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/DeathReport.lean) · [映射分片](../../mapping/procedural/community-corrections-death-report.md)

《社区矫正法》第51条规定：社区矫正对象在社区矫正期间死亡的，其监护人、家庭成员应当及时向社区矫正机构报告。社区矫正机构应当及时通知社区矫正决定机关、所在地的人民检察院、公安机关。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“在社区矫正期间死亡”“及时”“社区矫正决定机关、所在地的人民检察院、公安机关”的认定。

## 模型核到的边界

- **第51条第一句**：在社区矫正期间死亡 ∧ 监护人、家庭成员及时报告。
- **第51条第二句**：在社区矫正期间死亡 ∧ 社区矫正机构及时通知决定机关、检察院、公安机关。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“及时”**：时限。
2. **“监护人、家庭成员”**：范围与顺位。
3. **“所在地的人民检察院”**：层级。

## 范围与验证

- 模型证明的是第51条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.DeathReport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.DeathReport.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

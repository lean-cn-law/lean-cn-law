# 未成年对象的义务教育与年满十六周岁对象的就业帮扶：社区矫正法第55条

[English](../../en/topics/procedural/community-corrections-minor-education-employment.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/MinorEducationEmployment.lean) · [映射分片](../../mapping/procedural/community-corrections-minor-education-employment.md)

《社区矫正法》第55条规定：对未完成义务教育的未成年社区矫正对象，社区矫正机构应当通知并配合教育部门为其完成义务教育提供条件。未成年社区矫正对象的监护人应当依法保证其按时入学接受并完成义务教育。年满十六周岁的社区矫正对象有就业意愿的，社区矫正机构可以协调有关部门和单位为其提供职业技能培训，给予就业指导和帮助。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“未完成义务教育”“教育部门”“依法保证”“就业意愿”“有关部门和单位”的认定；“年满十六周岁”由 Nat 年龄阈值模型核验。

## 模型核到的边界

- **第55条第一款第一句**：未完成义务教育 ∧ 通知并配合教育部门 ∧ 提供条件。
- **第55条第一款第二句**：监护人 ∧ 依法保证按时入学并完成义务教育。
- **第55条第二款**：年满十六周岁 ∧ 有就业意愿 ∧ 协调提供培训与指导。
- **第55条第二款（阈值）**：年龄 ≥ 16 成立；< 16 否定（边界 15/16）。

## 算例与边界

- 年龄边界：15 否定、16 成立。

## 待法学复核的问题

1. **“未完成义务教育”**：范围。
2. **“有关部门和单位”**：协调机制。
3. **“就业意愿”**：认定。

## 范围与验证

- 模型证明的是第55条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorEducationEmployment`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorEducationEmployment.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

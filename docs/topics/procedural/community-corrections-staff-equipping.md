# 社区矫正机构工作人员的配备与职责：社区矫正法第10条

[English](../../en/topics/procedural/community-corrections-staff-equipping.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/StaffEquipping.lean) · [映射分片](../../mapping/procedural/community-corrections-staff-equipping.md)

《社区矫正法》第10条规定：社区矫正机构应当配备具有法律等专业知识的专门国家工作人员（以下称社区矫正机构工作人员），履行监督管理、教育帮扶等执法职责。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“专门国家工作人员”“法律等专业知识”“监督管理、教育帮扶等执法职责”的认定。

## 模型核到的边界

- **第10条（配备）**：配备专门国家工作人员 ∧ 具有法律等专业知识。
- **第10条（职责）**：履行监督管理职责 ∧ 教育帮扶职责 ∧ 执法职责。

## 算例与边界

- 二要件与三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“专门国家工作人员”**：范围。
2. **“法律等专业知识”**：标准。
3. **“监督管理、教育帮扶等执法职责”**：内容。

## 范围与验证

- 模型证明的是第10条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StaffEquipping`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StaffEquipping.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

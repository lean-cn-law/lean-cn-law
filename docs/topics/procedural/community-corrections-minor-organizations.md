# 群团组织协助与其他社会组织参与：社区矫正法第56条

[English](../../en/topics/procedural/community-corrections-minor-organizations.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/MinorOrganizations.lean) · [映射分片](../../mapping/procedural/community-corrections-minor-organizations.md)

《社区矫正法》第56条规定：共产主义青年团、妇女联合会、未成年人保护组织应当依法协助社区矫正机构做好未成年人社区矫正工作。国家鼓励其他未成年人相关社会组织参与未成年人社区矫正工作，依法给予政策支持。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“共青团、妇联、未成年人保护组织”“未成年人相关社会组织”“政策支持”的认定。

## 模型核到的边界

- **第56条第一款**：群团组织 ∧ 依法协助 ∧ 做好未成年人社区矫正工作。
- **第56条第二款**：国家鼓励社会组织 ∧ 参与 ∧ 依法给予政策支持。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“未成年人保护组织”**：范围。
2. **“政策支持”**：内容。
3. **“其他未成年人相关社会组织”**：范围。

## 范围与验证

- 模型证明的是第56条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorOrganizations`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorOrganizations.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

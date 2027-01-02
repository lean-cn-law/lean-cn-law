# 社会救助、社会保险、法律援助与协助义务：社区矫正法第43条

[English](../../en/topics/procedural/community-corrections-social-rights.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/SocialRights.lean) · [映射分片](../../mapping/procedural/community-corrections-social-rights.md)

《社区矫正法》第43条规定：社区矫正对象可以按照国家有关规定申请社会救助、参加社会保险、获得法律援助，社区矫正机构应当给予必要的协助。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“按照国家有关规定”“社会救助”“社会保险”“法律援助”“必要的协助”的认定。

## 模型核到的边界

- **第43条（权利事项）**：按国家有关规定 ∧ 申请社会救助 ∧ 参加社会保险 ∧ 获得法律援助。
- **第43条（机构协助）**：社区矫正对象行使上述权利 ∧ 社区矫正机构给予必要的协助。

## 算例与边界

- 四要件、二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“按照国家有关规定”**：依据。
2. **“社会救助、社会保险、法律援助”**：具体制度衔接。
3. **“必要的协助”**：范围。

## 范围与验证

- 模型证明的是第43条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.SocialRights`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.SocialRights.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

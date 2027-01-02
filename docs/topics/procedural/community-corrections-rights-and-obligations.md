# 社区矫正对象的义务与权利保障：社区矫正法第4条

[English](../../en/topics/procedural/community-corrections-rights-and-obligations.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/RightsAndObligations.lean) · [映射分片](../../mapping/procedural/community-corrections-rights-and-obligations.md)

《社区矫正法》第4条规定：社区矫正对象应当依法接受社区矫正，服从监督管理。社区矫正工作应当依法进行，尊重和保障人权。社区矫正对象依法享有的人身权利、财产权利和其他权利不受侵犯，在就业、就学和享受社会保障等方面不受歧视。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“社区矫正对象”“依法接受社区矫正”“服从监督管理”“依法进行”“尊重和保障人权”“受歧视”的认定与“人身权利、财产权利和其他权利不受侵犯”的原则宣示。

## 模型核到的边界

- **第4条第一款（义务）**：依法接受社区矫正 ∧ 服从监督管理 → 义务要求满足。
- **第4条第二款第一句（工作要求）**：社区矫正工作依法进行 ∧ 尊重和保障人权 → 工作要求满足。
- **第4条第二款第二句（不受歧视）**：社区矫正对象 ∧ 在就业、就学或享受社会保障等方面 ∧ 未受歧视 → 不受歧视要求满足。

## 算例与边界

- 各款合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“依法接受社区矫正”“服从监督管理”**：认定。
2. **“尊重和保障人权”**：具体要求。
3. **“在就业、就学和享受社会保障等方面不受歧视”**：范围与救济。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.RightsAndObligations`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.RightsAndObligations.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

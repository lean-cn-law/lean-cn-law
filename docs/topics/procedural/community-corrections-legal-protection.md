# 参与社区矫正工作的人员受法律保护：社区矫正法第15条

[English](../../en/topics/procedural/community-corrections-legal-protection.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/LegalProtection.lean) · [映射分片](../../mapping/procedural/community-corrections-legal-protection.md)

《社区矫正法》第15条规定：社区矫正机构工作人员和其他参与社区矫正工作的人员依法开展社区矫正工作，受法律保护。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“社区矫正机构工作人员”“其他参与社区矫正工作的人员”“依法开展社区矫正工作”“受法律保护”的具体内容。

## 模型核到的边界

- **第15条（受保护主体范围）**：社区矫正机构工作人员 ∨ 其他参与社区矫正工作的人员。
- **第15条（受法律保护）**：属于该人员范围 ∧ 依法开展社区矫正工作。

## 算例与边界

- 主体范围择一；保护条件合取。

## 待法学复核的问题

1. **“其他参与社区矫正工作的人员”**：范围。
2. **“依法开展社区矫正工作”**：要求。
3. **“受法律保护”**：内容与救济。

## 范围与验证

- 模型证明的是第15条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.LegalProtection`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.LegalProtection.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

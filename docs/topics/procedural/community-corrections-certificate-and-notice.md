# 解除社区矫正证明书与通知：社区矫正法第44条

[English](../../en/topics/procedural/community-corrections-certificate-and-notice.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/CertificateAndNotice.lean) · [映射分片](../../mapping/procedural/community-corrections-certificate-and-notice.md)

《社区矫正法》第44条规定：社区矫正对象矫正期满或者被赦免的，社区矫正机构应当向社区矫正对象发放解除社区矫正证明书，并通知社区矫正决定机关、所在地的人民检察院、公安机关。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“矫正期满或者被赦免”“解除社区矫正证明书”“社区矫正决定机关、所在地的人民检察院、公安机关”的认定。

## 模型核到的边界

- **第44条（发放证明）**：矫正期满或者被赦免 ∧ 发放解除社区矫正证明书。
- **第44条（通知）**：矫正期满或者被赦免 ∧ 通知决定机关、检察院、公安机关。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“矫正期满或者被赦免”**：认定。
2. **“解除社区矫正证明书”**：形式。
3. **“所在地的人民检察院”**：层级。

## 范围与验证

- 模型证明的是第44条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CertificateAndNotice`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CertificateAndNotice.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

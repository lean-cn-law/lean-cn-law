# 对正在实施的违法行为的制止与通知公安机关：社区矫正法第31条

[English](../../en/topics/procedural/community-corrections-stop-and-notify.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/StopAndNotify.lean) · [映射分片](../../mapping/procedural/community-corrections-stop-and-notify.md)

《社区矫正法》第31条规定：社区矫正机构发现社区矫正对象正在实施违反监督管理规定的行为或者违反人民法院禁止令等违法行为的，应当立即制止；制止无效的，应当立即通知公安机关到场处置。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“违反监督管理规定的行为”“违反人民法院禁止令等违法行为”“立即制止”“制止无效”“到场处置”的认定。

## 模型核到的边界

- **第31条第一句**：发现正在违法 ∧ 立即制止。
- **第31条第二句**：制止无效 ∧ 立即通知公安机关到场处置。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“违反监督管理规定的行为”**：范围。
2. **“违反人民法院禁止令等违法行为”**：范围。
3. **“立即”**：时限。

## 范围与验证

- 模型证明的是第31条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.StopAndNotify`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.StopAndNotify.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

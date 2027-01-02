# 信息化建设与信息共享：社区矫正法第5条

[English](../../en/topics/procedural/community-corrections-information-sharing.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/InformationSharing.lean) · [映射分片](../../mapping/procedural/community-corrections-information-sharing.md)

《社区矫正法》第5条规定：国家支持社区矫正机构提高信息化水平，运用现代信息技术开展监督管理和教育帮扶。社区矫正工作相关部门之间依法进行信息共享。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“国家支持”“信息化水平”“现代信息技术”“社区矫正工作相关部门”“依法进行信息共享”的认定。

## 模型核到的边界

- **第5条第一句**：国家支持 ∧ 提高信息化水平 ∧ 运用现代信息技术开展监督管理和教育帮扶。
- **第5条第二句**：社区矫正工作相关部门之间 ∧ 依法进行信息共享。

## 算例与边界

- 三要件、二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“信息化水平”**：标准。
2. **“现代信息技术”**：范围。
3. **“信息共享”**：范围与个人信息保护衔接。

## 范围与验证

- 模型证明的是第5条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InformationSharing`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InformationSharing.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

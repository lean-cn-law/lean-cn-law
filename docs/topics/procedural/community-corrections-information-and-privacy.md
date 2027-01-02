# 了解掌握情况、核实方式、配合义务与隐私保护：社区矫正法第26条

[English](../../en/topics/procedural/community-corrections-information-and-privacy.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/InformationAndPrivacy.lean) · [映射分片](../../mapping/procedural/community-corrections-information-and-privacy.md)

《社区矫正法》第26条规定：社区矫正机构应当了解掌握社区矫正对象的活动情况和行为表现。社区矫正机构可以通过通信联络、信息化核查、实地查访等方式核实有关情况，有关单位和个人应当予以配合。社区矫正机构开展实地查访等工作时，应当保护社区矫正对象的身份信息和个人隐私。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“活动情况和行为表现”“通信联络、信息化核查、实地查访等方式”“有关情况”“有关单位和个人”“身份信息和个人隐私”的认定。

## 模型核到的边界

- **第26条第一款第一句**：了解活动情况 ∧ 掌握行为表现。
- **第26条第一款第二句**：通过列明方式核实有关情况 ∧ 有关单位和个人配合。
- **第26条第二款**：开展实地查访等工作 ∧ 保护身份信息和个人隐私。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“通信联络、信息化核查、实地查访等方式”**：范围。
2. **“有关单位和个人”**：范围与配合限度。
3. **“身份信息和个人隐私”**：保护标准。

## 范围与验证

- 模型证明的是第26条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InformationAndPrivacy`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InformationAndPrivacy.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

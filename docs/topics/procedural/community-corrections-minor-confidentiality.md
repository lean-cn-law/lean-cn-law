# 未成年人身份信息与档案信息的保密：社区矫正法第54条

[English](../../en/topics/procedural/community-corrections-minor-confidentiality.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/MinorConfidentiality.lean) · [映射分片](../../mapping/procedural/community-corrections-minor-confidentiality.md)

《社区矫正法》第54条规定：社区矫正机构工作人员和其他依法参与社区矫正工作的人员对履行职责过程中获得的未成年人身份信息应当予以保密。除司法机关办案需要或者有关单位根据国家规定查询外，未成年社区矫正对象的档案信息不得提供给任何单位或者个人。依法进行查询的单位，应当对获得的信息予以保密。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“未成年人身份信息”“司法机关办案需要”“有关单位根据国家规定查询”“档案信息”“依法进行查询的单位”的认定。

## 模型核到的边界

- **第54条第一款**：工作人员或参与人员 ∧ 履职中获得身份信息 ∧ 保密。
- **第54条第二款（例外）**：档案信息 ∧ 司法机关办案需要或有关单位依规查询。
- **第54条第二款（禁止）**：档案信息 ∧ 不具有例外情形。
- **第54条第二款（查询单位）**：依法查询单位 ∧ 对获得信息保密。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“未成年人身份信息”**：范围。
2. **“司法机关办案需要”**：认定。
3. **“有关单位根据国家规定查询”**：范围。

## 范围与验证

- 模型证明的是第54条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorConfidentiality`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorConfidentiality.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

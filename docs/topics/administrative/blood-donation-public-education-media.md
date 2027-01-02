# 献血宣传教育与新闻媒介公益宣传：献血法第5条

[English](../../en/topics/administrative/blood-donation-public-education-media.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/BloodDonation/PublicEducationAndMedia.lean) · [映射分片](../../mapping/administrative/blood-donation-public-education-media.md)

《献血法》第5条规定各级人民政府采取措施宣传献血意义、普及科学知识并开展预防控制经血液途径传播疾病的教育，以及新闻媒介开展献血社会公益性宣传。

## 法源与范围

- 《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）。
- 分款建模，彼此不重复。
- 未纳入：政府措施、宣传教育内容及媒体公益宣传的具体认定。

## 模型核到的边界

- **第5条第1款**：各级政府采取措施 ∧ 广泛宣传意义 ∧ 普及科学知识 ∧ 开展预防控制经血液途径传播疾病教育。
- **第5条第2款**：新闻媒介 ∧ 开展献血社会公益性宣传。

## 算例与边界

- 各合取要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“社会公益性宣传”**：公益宣传的认定与时长要求。
2. **“预防和控制经血液途径传播的疾病的教育”**：教育范围。

## 范围与验证

- 模型证明的是第5条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.BloodDonation.PublicEducationAndMedia`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/PublicEducationAndMedia.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 办理偷越国（边）境人员出入境证件罪、放行偷越国（边）境人员罪：刑法第415条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-border-crossing-staff-abuse.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/BorderCrossingStaffAbuseCrime.lean) · [映射分片](../../mapping/criminal/criminal-border-crossing-staff-abuse.md)

《刑法》第415条规定：负责办理护照、签证以及其他出入境证件的国家机关工作人员，对明知是企图偷越国（边）境的人员，予以办理出入境证件的，或者边防、海关等国家机关工作人员，对明知是偷越国（边）境的人员，予以放行的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百一十五条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“负责办理护照、签证以及其他出入境证件的国家机关工作人员”“边防、海关等国家机关工作人员”“明知”“偷越国（边）境”“办理出入境证件”“放行”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第415条（构成要件）**：为明知是企图偷越国（边）境的人员办理出入境证件 ∨ 对明知是偷越国（边）境的人员予以放行 → 构成要件成立。
- **第415条（两档法定刑）**：构成要件成立且不属情节严重 → 基本档；构成要件成立且情节严重 → 情节严重档；两档互斥。
- **第415条有期徒刑幅度**：基本档三年以下 = 6–36 个月；情节严重档三年以上七年以下 = 36–84 个月。

## 算例与边界

- 择一要件：任一行为成立 → 成立；两种行为均否定 → 否定；一种未定、另一种否定 → 未定；一种未定、另一成立 → 成立。
- 两档互斥：构成要件成立且情节严重未定时，两档均为未定。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；36–84 档 35 个月否定、36 与 84 个月成立、85 个月否定。

## 待法学复核的问题

1. **“负责办理……出入境证件的国家机关工作人员”与“边防、海关等国家机关工作人员”**：两类主体范围。
2. **“明知”**：认定标准。
3. **“偷越国（边）境”**：认定标准。
4. **“情节严重”**：认定标准。
5. **与偷越国（边）境罪的共犯界限**：留待法学复核。

## 范围与验证

- 模型证明的是第415条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BorderCrossingStaffAbuseCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BorderCrossingStaffAbuseCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

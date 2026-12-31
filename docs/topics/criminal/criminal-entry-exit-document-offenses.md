# 提供伪造、变造的出入境证件罪、出售出入境证件罪：刑法第320条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-entry-exit-document-offenses.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/EntryExitDocumentOffenses.lean) · [映射分片](../../mapping/criminal/criminal-entry-exit-document-offenses.md)

《刑法》第320条规定：为他人提供伪造、变造的护照、签证等出入境证件，或者出售护照、签证等出入境证件的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文（含第319条骗取出境证件罪）不重复。
- 未纳入：“伪造、变造”“出入境证件”“为他人提供”“出售”“情节严重”的认定与罚金数额，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第320条（构成要件）**：为他人提供伪造、变造的护照、签证等出入境证件 ∨ 出售护照、签证等出入境证件 → 构成要件成立。
- **第320条（两档法定刑）**：构成要件成立且不属情节严重 → 基本档；构成要件成立且情节严重 → 情节严重档；两档互斥。
- **第320条有期徒刑幅度**：基本档五年以下 = 6–60 个月；情节严重档五年以上有期徒刑依第45条上限十五年为 60–180 个月（本条无拘役、管制，罚金不在本模型）。

## 算例与边界

- 择一要件：任一行为成立 → 成立；两种行为均否定 → 否定；一种未定、另一种否定 → 未定；一种未定、另一成立 → 成立。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–180 档 59 个月否定、60 与 180 个月成立、181 个月否定。
- 两档互斥：构成要件成立且情节严重未定时，两档均为未定。

## 待法学复核的问题

1. **“为他人提供”**：提供行为的范围（如出借、转让等是否包括）。
2. **“出入境证件”**：证件范围。
3. **“情节严重”**：认定标准。
4. **“五年以上有期徒刑”**：依第45条上限十五年是否当然适用，以及与第50条、第69条的衔接。

## 范围与验证

- 模型证明的是第320条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EntryExitDocumentOffenses`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EntryExitDocumentOffenses.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

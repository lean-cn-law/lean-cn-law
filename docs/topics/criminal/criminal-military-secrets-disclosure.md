# 故意或者过失泄露军事秘密罪：刑法第432条的构成要件、战时加重与有期徒刑幅度

[English](../../en/topics/criminal/criminal-military-secrets-disclosure.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/MilitarySecretsDisclosureCrime.lean) · [映射分片](../../mapping/criminal/criminal-military-secrets-disclosure.md)

《刑法》第432条规定：违反保守国家秘密法规，故意或者过失泄露军事秘密，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上十年以下有期徒刑。战时犯前款罪的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百三十二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“违反保守国家秘密法规”“故意或者过失泄露军事秘密”“军事秘密”“情节严重”“情节特别严重”“战时”的认定，拘役、无期徒刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第432条第一款（构成要件）**：违反保守国家秘密法规 ∧ 故意或者过失泄露军事秘密 ∧ 情节严重 → 构成要件成立。
- **第432条第一款（两档法定刑）**：基本档（情节未达特别严重）五年以下有期徒刑或者拘役；加重档（情节特别严重）五年以上十年以下有期徒刑；两档互斥。
- **第432条第一款有期徒刑幅度**：基本档 6–60 个月；加重档 60–120 个月。
- **第432条第二款（战时两档法定刑）**：战时犯前款罪（情节未达特别严重）五年以上十年以下有期徒刑；情节特别严重十年以上有期徒刑或者无期徒刑（无期徒刑不在本模型）；两档互斥。
- **第432条第二款有期徒刑幅度**：战时基本档 60–120 个月；特别严重档 120–180 个月（第45条十五年上限）。

## 算例与边界

- 第一款三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 两档互斥：构成要件成立且情节特别严重时基本档否定；情节特别严重未定时两档均为未定。
- 月数边界：6–60 档 5/6/60/61；60–120 档 59/60/120/121；120–180 档 119/120/180/181。

## 待法学复核的问题

1. **“故意或者过失泄露军事秘密”**：行为形式与“泄露”认定。
2. **“军事秘密”**：范围。
3. **“情节严重”“情节特别严重”**：认定标准。
4. **“战时”**：认定标准。

## 范围与验证

- 模型证明的是第432条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MilitarySecretsDisclosureCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MilitarySecretsDisclosureCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

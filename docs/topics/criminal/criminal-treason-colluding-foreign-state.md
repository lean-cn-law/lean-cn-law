# 背叛国家罪：刑法第102条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-treason-colluding-foreign-state.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/TreasonColludingForeignStateCrime.lean) · [映射分片](../../mapping/criminal/criminal-treason-colluding-foreign-state.md)

《刑法》第102条规定：勾结外国，危害中华人民共和国的主权、领土完整和安全的，处无期徒刑或者十年以上有期徒刑。与境外机构、组织、个人相勾结，犯前款罪的，依照前款的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百零二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“勾结外国”“与境外机构、组织、个人相勾结”“危害主权、领土完整和安全”的认定，无期徒刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第102条第一款（构成要件）**：勾结外国 ∧ 危害中华人民共和国的主权、领土完整和安全 → 构成要件成立。
- **第102条有期徒刑幅度**：十年以上有期徒刑依第45条上限十五年为 120–180 个月（无期徒刑不在本模型）。
- **第102条第二款（构成要件）**：与境外机构、组织、个人相勾结 ∧ 犯前款罪 → 依照前款的规定处罚。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。
- 月数边界：119 个月否定、120 与 180 个月成立、181 个月否定。

## 待法学复核的问题

1. **“勾结外国”**：含义与形式。
2. **“危害中华人民共和国的主权、领土完整和安全”**：认定标准。
3. **“境外机构、组织、个人”**：范围。
4. **无期徒刑的适用**：不在本模型。

## 范围与验证

- 模型证明的是第102条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TreasonColludingForeignStateCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TreasonColludingForeignStateCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

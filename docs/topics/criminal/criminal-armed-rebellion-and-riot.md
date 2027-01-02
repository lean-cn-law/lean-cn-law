# 武装叛乱、暴乱罪：刑法第104条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-armed-rebellion-and-riot.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ArmedRebellionAndRiotCrime.lean) · [映射分片](../../mapping/criminal/criminal-armed-rebellion-and-riot.md)

《刑法》第104条规定：组织、策划、实施武装叛乱或者武装暴乱的，对首要分子或者罪行重大的，处无期徒刑或者十年以上有期徒刑；对积极参加的，处三年以上十年以下有期徒刑；对其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。策动、胁迫、勾引、收买国家机关工作人员、武装部队人员、人民警察、民兵进行武装叛乱或者武装暴乱的，依照前款的规定从重处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百零四条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“组织、策划、实施”“武装叛乱或者武装暴乱”“策动、胁迫、勾引、收买”“国家机关工作人员、武装部队人员、人民警察、民兵”的认定，无期徒刑、拘役、管制、剥夺政治权利，第二款“从重处罚”的幅度，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第104条第一款（构成要件）**：组织、策划、实施 ∧ 武装叛乱或者武装暴乱 → 构成要件成立。
- **第104条第二款（构成要件）**：策动、胁迫、勾引、收买国家机关工作人员、武装部队人员、人民警察、民兵 ∧ 进行武装叛乱或者武装暴乱 → 依照前款的规定从重处罚。
- **第104条有期徒刑幅度**：首要分子或者罪行重大档十年以上有期徒刑依第45条上限十五年为 120–180 个月；积极参加档三年以上十年以下 = 36–120 个月；其他参加档三年以下 = 6–36 个月。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。
- 月数边界：120–180 档 119 个月否定、120 与 180 个月成立、181 个月否定；36–120 档 35 个月否定、36 与 120 个月成立、121 个月否定；6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“组织、策划、实施”**：行为形式。
2. **“武装叛乱或者武装暴乱”**：认定标准。
3. **三类人员分类与“从重处罚”幅度**：不在本模型的量刑部分。
4. **无期徒刑、拘役、管制、剥夺政治权利的适用**：不在本模型。

## 范围与验证

- 模型证明的是第104条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ArmedRebellionAndRiotCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ArmedRebellionAndRiotCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

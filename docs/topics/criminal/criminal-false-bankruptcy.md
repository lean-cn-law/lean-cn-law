# 虚假破产罪：刑法第162条之二

[English](../../en/topics/criminal/criminal-false-bankruptcy.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/FalseBankruptcyCrime.lean) · [映射分片](../../mapping/criminal/criminal-false-bankruptcy.md)

《刑法》第162条之二规定：公司、企业通过隐匿财产、承担虚构的债务或者以其他方法转移、处分财产，实施虚假破产，严重损害债权人或者其他人利益的，对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百六十二条之二；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“隐匿财产、承担虚构的债务或者以其他方法转移、处分财产”“虚假破产”“严重损害债权人或者其他人利益”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，拘役。

## 模型核到的边界

- **第162条之二（构成要件）**：三要件合取。
- **第162条之二有期徒刑幅度**：五年以下 = 6–60 个月。
- **第162条之二罚金幅度**：20,000–200,000 元。

## 算例与边界

- 三要件合取；月数边界 5/6/60/61；罚金边界 19,999/20,000/200,000/200,001。

## 待法学复核的问题

1. **“以其他方法转移、处分财产”**：范围。
2. **“实施虚假破产”**：认定。
3. **“严重损害债权人或者其他人利益”**：认定标准。
4. **“直接负责的主管人员和其他直接责任人员”**：范围。

## 范围与验证

- 模型证明的是第162条之二所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseBankruptcyCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.FalseBankruptcyCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

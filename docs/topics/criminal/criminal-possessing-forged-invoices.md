# 持有伪造的发票罪：刑法第210条之一

[English](../../en/topics/criminal/criminal-possessing-forged-invoices.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PossessingForgedInvoicesCrime.lean) · [映射分片](../../mapping/criminal/criminal-possessing-forged-invoices.md)

《刑法》第210条之一规定：明知是伪造的发票而持有，数量较大的，处二年以下有期徒刑、拘役或者管制，并处罚金；数量巨大的，处二年以上七年以下有期徒刑，并处罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百一十条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“明知是伪造的发票而持有”“数量较大”“数量巨大”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，拘役、管制。

## 模型核到的边界

- **第210条之一第一款**：两档法定刑（基本档与数量巨大档互斥）；有期徒刑幅度 6–24、24–84 个月。
- **第210条之一第二款**：单位犯罪的适用。

## 算例与边界

- 月数边界：6–24 档 5/6/24/25；24–84 档 23/24/84/85。

## 待法学复核的问题

1. **“明知是伪造的发票而持有”**：明知与持有认定。
2. **“数量较大”“数量巨大”**：数额标准。
3. **“发票”范围**：与第209条发票类型的衔接。

## 范围与验证

- 模型证明的是第210条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PossessingForgedInvoicesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.PossessingForgedInvoicesCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

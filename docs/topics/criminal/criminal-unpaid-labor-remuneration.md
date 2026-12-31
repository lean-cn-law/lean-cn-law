# 拒不支付劳动报酬罪：刑法第276条之一

[English](../../en/topics/criminal/criminal-unpaid-labor-remuneration.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnpaidLaborRemunerationCrime.lean) · [映射分片](../../mapping/criminal/criminal-unpaid-labor-remuneration.md)

《刑法》第276条之一规定：以转移财产、逃匿等方法逃避支付劳动者的劳动报酬或者有能力支付而不支付劳动者的劳动报酬，数额较大，经政府有关部门责令支付仍不支付的，处三年以下有期徒刑或者拘役，并处或者单处罚金；造成严重后果的，处三年以上七年以下有期徒刑，并处罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。有前两款行为，尚未造成严重后果，在提起公诉前支付劳动者的劳动报酬，并依法承担相应赔偿责任的，可以减轻或者免除处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百七十六条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“数额较大”“经政府有关部门责令支付”“造成严重后果”“直接负责的主管人员和其他直接责任人员”的认定与宣告刑裁量，拘役。

## 模型核到的边界

- **第276条之一第一款**：三要件构成要件；两档法定刑（基本档、造成严重后果档互斥）；有期徒刑幅度 6–36、36–84 个月。
- **第276条之一第二款**：单位犯罪的适用。
- **第276条之一第三款**：从宽四要件合取。

## 算例与边界

- 月数边界：6–36 档 5/6/36/37；36–84 档 35/36/84/85。

## 待法学复核的问题

1. **“数额较大”**：标准。
2. **“经政府有关部门责令支付”**：程序与形式。
3. **“造成严重后果”**：认定标准。
4. **“直接负责的主管人员和其他直接责任人员”**：范围。

## 范围与验证

- 模型证明的是第276条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnpaidLaborRemunerationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.UnpaidLaborRemunerationCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

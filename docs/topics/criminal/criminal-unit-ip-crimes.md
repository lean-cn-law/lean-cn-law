# 单位犯本节侵犯知识产权之罪：刑法第220条的二要件

[English](../../en/topics/criminal/criminal-unit-ip-crimes.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnitIpCrimesCrime.lean) · [映射分片](../../mapping/criminal/criminal-unit-ip-crimes.md)

《刑法》第220条规定：单位犯本节第二百一十三条至第二百一十九条之一规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照本节各该条的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百二十条。
- 与既有模块不重复。
- 未纳入：“单位”“本节第213条至第219条之一规定之罪”“直接负责的主管人员和其他直接责任人员”的认定，本节各该条的构成要件与法定刑。

## 模型核到的边界

- **第220条（单位犯本节之罪）**：单位 ∧ 犯本节第213条至第219条之一规定之罪之一 → 对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依照本节各该条的规定处罚。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。

## 待法学复核的问题

1. **“单位”**：范围。
2. **所列各条（第213条至第219条之一）**：各自模型与第220条的衔接。
3. **“直接负责的主管人员和其他直接责任人员”**：范围。

## 范围与验证

- 模型证明的是第220条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitIpCrimesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitIpCrimesCrime.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

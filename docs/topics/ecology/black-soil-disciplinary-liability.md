# 违反本法的行政处分分级：黑土地保护法第29条

[English](../../en/topics/ecology/black-soil-disciplinary-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/DisciplinaryLiability.lean) · [映射分片](../../mapping/ecology/black-soil-disciplinary-liability.md)

《黑土地保护法》第29条规定对截留挪用资金、未及时查处破坏黑土地行为等列举行为，按情节一般、较重、严重分别给予警告记过记大过、降级撤职、开除处分。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：列举行为、情节轻重、处分档次及责任人员的具体认定。

## 模型核到的边界

- **第29条（一般）**：实施列举行为之一 ∧ 情节一般时，给予警告、记过或记大过处分。
- **第29条（情节较重）**：实施列举行为之一 ∧ 情节较重时，给予降级或撤职处分。
- **第29条（情节严重）**：实施列举行为之一 ∧ 情节严重时，给予开除处分。

## 算例与边界

- 三个档次分别为条件规范：前提任一不成立视为未触发而成立；前提均成立且给予对应处分时成立；前提均成立而未给予对应处分时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“情节较重”“情节严重”**：具体衡量标准与认定主体。
2. **“直接负责的主管人员和其他直接责任人员”**：范围界定与责任划分。
3. **三类列举行为**：与挪用公款、玩忽职守等刑事责任的衔接。

## 范围与验证

- 模型证明的是第29条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.DisciplinaryLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/DisciplinaryLiability.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 司法工作人员的范围：刑法第94条的四类职责

[English](../../en/topics/criminal/criminal-judicial-personnel-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/JudicialPersonnelDefinitionCrime.lean) · [映射分片](../../mapping/criminal/criminal-judicial-personnel-definition.md)

《刑法》第94条规定：本法所称司法工作人员，是指有侦查、检察、审判、监管职责的工作人员。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十四条。
- 与既有总则模块不重复。
- 未纳入：“侦查职责”“检察职责”“审判职责”“监管职责”的认定，具体人员身份与职责的事实判断，第93条国家工作人员范围。

## 模型核到的边界

- **第94条（司法工作人员范围）**：具有侦查、检察、审判、监管职责之一 → 属于司法工作人员。

## 算例与边界

- 四类择一：任一职责成立 → 属于司法工作人员；四类均否定 → 不属于；一项未定、其余否定 → 未定。

## 待法学复核的问题

1. **“侦查职责”“检察职责”“审判职责”“监管职责”**：各自范围。
2. **非在编人员或受托人员是否属于**：留待法学复核。
3. **第93条国家工作人员范围的衔接**：不在本模型。

## 范围与验证

- 模型证明的是第94条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.JudicialPersonnelDefinitionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/JudicialPersonnelDefinitionCrime.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

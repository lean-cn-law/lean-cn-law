# 再保险的定义与书面告知义务：保险法第28条

[English](../../en/topics/civil-commercial/insurance-reinsurance-definition-disclosure.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceDefinitionAndDisclosure.lean) · [映射分片](../../mapping/civil-commercial/insurance-reinsurance-definition-disclosure.md)

《保险法》第28条规定再保险的定义及再保险分出人应再保险接受人要求的书面告知义务。

## 法源与范围

- 《中华人民共和国保险法》（cn_03_010，2015-04-24 修正并施行）。
- 分款建模，彼此不重复。
- 未纳入：各项事实与法律概念的具体认定。

## 模型核到的边界

- **第28条第1款**：保险人将其承担的保险业务 ∧ 以分保形式部分转移给其他保险人 → 为再保险。
- **第28条第2款**：应再保险接受人要求 ∧ 再保险分出人书面告知其自负责任及原保险有关情况。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“部分转移”**：比例与形式认定。
2. **“自负责任及原保险的有关情况”**：告知范围与书面形式。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Insurance.ReinsuranceDefinitionAndDisclosure`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Insurance/ReinsuranceDefinitionAndDisclosure.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

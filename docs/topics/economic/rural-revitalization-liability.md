# 不履行职责与违法行为的法律责任：乡村振兴促进法第73条

[English](../../en/topics/economic/rural-revitalization-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/RuralRevitalization/Liability.lean) · [映射分片](../../mapping/economic/rural-revitalization-liability.md)

《乡村振兴促进法》第73条分两款规定政府及部门不履职的责任追究，以及违反相关法律法规的处罚与刑事责任。

## 法源与范围

- 《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）。
- 与既有 `RuralRevitalization` 各模块不重复。
- 未纳入：履职情况、违法行为、犯罪构成及责任追究、处罚的具体认定。

## 模型核到的边界

- **第73条第1款**：不履行或不正确履行职责成立时，须依规追究责任并依法处分直接责任人员。
- **第73条第2款**：违反农产品质量安全、生态环境保护、土地管理等法律法规成立时，须由主管部门依法处罚；违反且构成犯罪成立时，须依法追究刑事责任。

## 算例与边界

- 条件不成立时视为未触发而成立；条件成立且后果全部成立时成立；条件成立而任一后果否定时否定；相关事实未定时按强克莱尼语义传播未定。

## 待法学复核的问题

1. **第1款“不履行或者不正确履行职责”**：与行政处分、政务处分法的衔接及“直接负责的主管人员”认定。
2. **第2款“构成犯罪的”**：是否以刑事判决确定为前提，抑或行政认定即可判断。

## 范围与验证

- 模型证明的是第73条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.RuralRevitalization.Liability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/Liability.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

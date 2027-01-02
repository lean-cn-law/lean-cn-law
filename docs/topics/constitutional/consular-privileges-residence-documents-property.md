# 领事官员寓所、文书信件与财产不受侵犯：领事特权与豁免条例第13条

[English](../../en/topics/constitutional/consular-privileges-residence-documents-property.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/ResidenceDocumentsProperty.lean) · [映射分片](../../mapping/constitutional/consular-privileges-residence-documents-property.md)

《领事特权与豁免条例》第13条规定领事官员的寓所、文书和信件不受侵犯，财产不受侵犯但第14条另有规定的除外。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 分款建模，彼此不重复。
- 未纳入：寓所、文书信件、财产范围及第14条例外的具体认定。

## 模型核到的边界

- **第13条第1款**：领事官员寓所不受侵犯。
- **第13条第2款**：领事官员文书和信件不受侵犯。
- **第13条第3款**：领事官员财产不受侵犯 ∧ 第14条未另有规定。

## 算例与边界

- 单要件模型成立/否定/未定；第3款为合取加例外排除。

## 待法学复核的问题

1. **“寓所”**：是否包括馆长寓所与领事官员私人居所区别。
2. **“本条例第十四条另有规定”**：例外范围。

## 范围与验证

- 模型证明的是第13条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ResidenceDocumentsProperty`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ResidenceDocumentsProperty.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

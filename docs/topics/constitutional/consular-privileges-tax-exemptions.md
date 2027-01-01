# 领馆馆舍和馆长寓所及公务规费免纳捐税：领事特权与豁免条例第5条

[English](../../en/topics/constitutional/consular-privileges-tax-exemptions.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/TaxExemptions.lean) · [映射分片](../../mapping/constitutional/consular-privileges-tax-exemptions.md)

《领事特权与豁免条例》第5条规定领馆馆舍和馆长寓所免纳捐税（特定服务所收费用不在此限），领馆办理公务所收规费和手续费免纳捐税。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 分款及分句建模，第1款两个模型共用完整引文。
- 未纳入：馆舍寓所范围、特定服务、规费手续费及税种的具体认定。

## 模型核到的边界

- **第5条第1款免税原则**：领馆馆舍和馆长寓所免纳捐税。
- **第5条第1款但书**：特定服务所收费用不在此限。
- **第5条第2款**：领馆办理公务所收规费和手续费免纳捐税。

## 算例与边界

- 各模型为单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“为其提供特定服务”**：服务范围与收费界定。
2. **“规费和手续费”**：收入用途与免税范围。

## 范围与验证

- 模型证明的是第5条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/TaxExemptions.lean --check-downstream`：生成 4 个候选（4 有效、0 无效），拦截 4/4，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

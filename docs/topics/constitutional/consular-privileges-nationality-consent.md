# 领事官员国籍与任命同意：领事特权与豁免条例第2条

[English](../../en/topics/constitutional/consular-privileges-nationality-consent.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/NationalityAndConsent.lean) · [映射分片](../../mapping/constitutional/consular-privileges-nationality-consent.md)

《领事特权与豁免条例》第2条规定领事官员应当具有派遣国国籍；特定情形委派须征得中国主管机关同意；中国主管机关可以随时撤销同意。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 分句建模，共用完整引文。
- 未纳入：国籍、永久居留、同意及撤销的具体认定。

## 模型核到的边界

- **第一句**：领事官员具有派遣国国籍。
- **第二句**：不属特定国籍/永居情形 ∨ 已征得中国主管机关同意。
- **第三句**：中国主管机关可以随时撤销同意。

## 算例与边界

- 第二句为条件式：条件否定时成立；条件成立且未同意时否定；条件未定且未同意时未定。

## 待法学复核的问题

1. **“派遣国在中国永久居留的人”**：永久居留身份认定。
2. **“中国主管机关的同意”**：同意形式与撤销效果。

## 范围与验证

- 模型证明的是第2条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.NationalityAndConsent`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/NationalityAndConsent.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

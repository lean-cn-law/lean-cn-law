# 劳务军事义务免除与外国人登记居留许可义务免除：领事特权与豁免条例第18条

[English](../../en/topics/constitutional/consular-privileges-service-registration-exemptions.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/ServiceAndRegistrationExemptions.lean) · [映射分片](../../mapping/constitutional/consular-privileges-service-registration-exemptions.md)

《领事特权与豁免条例》第18条规定领馆成员免除一切个人和公共劳务以及军事义务；领事官员和领馆行政技术人员免除中国法律法规关于外国人登记和居留许可所规定的义务。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 分款建模，彼此不重复。
- 未纳入：人员范围、劳务军事义务及登记居留许可义务的具体认定。

## 模型核到的边界

- **第18条第1款**：领馆成员免除一切个人和公共劳务以及军事义务。
- **第18条第2款**：领事官员和领馆行政技术人员免除外国人登记和居留许可义务。

## 算例与边界

- 各模型为单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“一切个人和公共劳务”**：劳务类型与例外。
2. **“关于外国人登记和居留许可”**：与出入境管理法规的衔接。

## 范围与验证

- 模型证明的是第18条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.ServiceAndRegistrationExemptions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/ServiceAndRegistrationExemptions.lean --check-downstream`：生成 4 个候选（4 有效、0 无效），拦截 4/4，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

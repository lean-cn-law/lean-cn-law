# 过境或者逗留期间享有豁免和不受侵犯的人员：领事特权与豁免条例第23条

[English](../../en/topics/constitutional/consular-privileges-transiting-persons.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/TransitingPersons.lean) · [映射分片](../../mapping/constitutional/consular-privileges-transiting-persons.md)

《领事特权与豁免条例》第23条规定两类在中国过境或逗留期间享有所必需豁免和不受侵犯的人员。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 与既有 `ConsularPrivileges` 模块不重复。
- 未纳入：领事官员身份、途经第三国身份及签证护照的具体认定。

## 模型核到的边界

- **第(一)项**：途经中国的外国驻第三国领事官员及共同生活的配偶和未成年子女。
- **第(二)项**：持有中国外交签证或与中国互免签证国家外交护照的外国领事官员。

## 算例与边界

- 两项任一成立即成立；两项均否定时否定；两项均未成立且至少一项未定时未定。

## 待法学复核的问题

1. **“途经中国”**：过境认定。
2. **“与中国互免签证国家外交护照”**：互免安排范围。

## 范围与验证

- 模型证明的是第23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.TransitingPersons`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/TransitingPersons.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

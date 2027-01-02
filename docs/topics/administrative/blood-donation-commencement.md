# 施行日期：献血法第24条

[English](../../en/topics/administrative/blood-donation-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/BloodDonation/Commencement.lean) · [映射分片](../../mapping/administrative/blood-donation-commencement.md)

《献血法》第24条规定：本法自1998年10月1日起施行。

## 法源与范围

- 《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）。
- 与既有 `BloodDonation` 模块不重复。
- 未纳入：施行日期之外的具体施行效果。

## 模型核到的边界

- **第24条**：施行日期为有效的 1998 年 10 月 1 日 ∧ 本法自该日起施行。

## 算例与边界

- 1998-10-01 且施行事实成立时成立；1998-10-02、1998-09-30、1999-10-01 或施行事实否定时否定；施行事实未定时未定。

## 待法学复核的问题

1. **“1998年10月1日起施行”**：与相关配套规定时间效力的衔接。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.BloodDonation.Commencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/Commencement.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 施行日期：电子签名法第36条

[English](../../en/topics/civil-commercial/electronic-signature-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/Commencement.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-commencement.md)

《电子签名法》第36条规定本法自2005年4月1日起施行。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正，文本保留原施行日期条款）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：施行日期与施行事实的具体认定。

## 模型核到的边界

- **第36条**：施行日期为2005-04-01 ∧ 本法自2005年4月1日起施行。

## 算例与边界

- 日期为2005-04-01 且施行事实成立时成立；2005-03-31、2005-04-02、2006-04-01、2019-04-23 否定；非法日期失败关闭。

## 待法学复核的问题

1. **“2005年4月1日起施行”**：是否包括当日。
2. 合并版元数据 effective 日期（2019-04-23）与原施行日期条款的关系。

## 范围与验证

- 模型证明的是第36条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.Commencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/Commencement.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

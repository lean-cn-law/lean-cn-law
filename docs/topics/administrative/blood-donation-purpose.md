# 立法目的：献血法第1条

[English](../../en/topics/administrative/blood-donation-purpose.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/BloodDonation/Purpose.lean) · [映射分片](../../mapping/administrative/blood-donation-purpose.md)

《献血法》第1条规定：为保证医疗临床用血需要和安全，保障献血者和用血者身体健康，发扬人道主义精神，促进社会主义物质文明和精神文明建设，制定本法。

## 法源与范围

- 《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）。
- 与既有 `BloodDonation` 模块不重复。
- 未纳入：四项目的实现及具体认定。

## 模型核到的边界

- **第1条**：保证医疗临床用血需要和安全 ∧ 保障献血者和用血者身体健康 ∧ 发扬人道主义精神 ∧ 促进社会主义物质文明和精神文明建设。

## 算例与边界

- 四项目的全部成立时成立；任一目的否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“人道主义精神”**：立法目的的解释作用。
2. **“社会主义物质文明和精神文明建设”**：目的条款的规范效力。

## 范围与验证

- 模型证明的是第1条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.BloodDonation.Purpose`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/Purpose.lean --check-downstream`：生成 13 个候选（13 有效、0 无效），拦截 13/13，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

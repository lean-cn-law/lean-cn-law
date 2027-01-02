# 卫生行政部门监督管理与红十字会参与推动：献血法第4条

[English](../../en/topics/administrative/blood-donation-supervision-red-cross.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/BloodDonation/SupervisionAndRedCross.lean) · [映射分片](../../mapping/administrative/blood-donation-supervision-red-cross.md)

《献血法》第4条规定县级以上各级人民政府卫生行政部门监督管理献血工作，各级红十字会依法参与、推动献血工作。

## 法源与范围

- 《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）。
- 分款建模，彼此不重复。
- 未纳入：行政部门层级、红十字会主体资格及监督管理和参与推动行为的具体认定。

## 模型核到的边界

- **第4条第1款**：县级以上各级人民政府卫生行政部门 ∧ 监督管理献血工作。
- **第4条第2款**：各级红十字会 ∧ 依法参与、推动献血工作。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“卫生行政部门”**：层级及职责分工。
2. **“依法参与、推动”**：红十字会推动行为的法律边界。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.BloodDonation.SupervisionAndRedCross`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/SupervisionAndRedCross.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 监督管理部门工作人员不依法履职的行政处分与刑事责任：电子签名法第33条

[English](../../en/topics/civil-commercial/electronic-signature-supervising-personnel.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/SupervisingPersonnelLiability.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-supervising-personnel.md)

《电子签名法》第33条规定监督管理部门工作人员不依法履行职责的处分与刑责。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：不依法履职、行政处分及犯罪构成的具体认定。

## 模型核到的边界

- **行政处分**：已依法履职 ∨ 不依法履职时依法给予处分。
- **刑事责任**：未构成犯罪 ∨ 构成犯罪时依法追究。

## 算例与边界

- 两模型为条件式：条件否定时成立，条件成立且后果成立时成立，条件成立而未后果时否定，条件未定且未后果时未定。

## 待法学复核的问题

1. **“行政许可、监督管理职责”**：职责来源。
2. **“构成犯罪的，依法追究刑事责任”**：罪名衔接。

## 范围与验证

- 模型证明的是第33条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.SupervisingPersonnelLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/SupervisingPersonnelLiability.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

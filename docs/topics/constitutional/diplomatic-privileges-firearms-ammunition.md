# 使馆及使馆人员携运自用枪支子弹入境：外交特权与豁免条例第19条

[English](../../en/topics/constitutional/diplomatic-privileges-firearms-ammunition.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FirearmsAndAmmunition.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-firearms-ammunition.md)

《外交特权与豁免条例》第19条规定使馆和使馆人员携运自用的枪支、子弹入境，必须经中国政府批准并按中国政府有关规定办理。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 与既有 `DiplomaticPrivileges` 模块不重复。
- 未纳入：自用枪支子弹、批准及按规定办理的具体认定。

## 模型核到的边界

- **第19条**：携运自用枪支子弹入境 ∧ 经中国政府批准 ∧ 按中国政府有关规定办理。

## 算例与边界

- 三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“自用”**：数量与用途认定。
2. **“中国政府的有关规定”**：枪支管理法规的衔接。

## 范围与验证

- 模型证明的是第19条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FirearmsAndAmmunition`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/FirearmsAndAmmunition.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

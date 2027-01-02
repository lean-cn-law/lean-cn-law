# 来访外国国家元首、政府首脑、外交部长等：外交特权与豁免条例第23条

[English](../../en/topics/constitutional/diplomatic-privileges-visiting-officials.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/VisitingHighOfficials.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-visiting-officials.md)

《外交特权与豁免条例》第23条规定来中国访问的外国国家元首、政府首脑、外交部长及其他具有同等身份的官员，享有本条例所规定的特权与豁免。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 与既有 `DiplomaticPrivileges` 模块不重复。
- 未纳入：来访高级官员身份与特权豁免享有的具体认定。

## 模型核到的边界

- **第23条**：来访外国国家元首、政府首脑、外交部长或同等身份官员 ∧ 享有本条例规定特权与豁免。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“其他具有同等身份的官员”**：范围例举与认定。
2. **“本条例所规定的特权与豁免”**：援引范围与期限。

## 范围与验证

- 模型证明的是第23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.VisitingHighOfficials`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/VisitingHighOfficials.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

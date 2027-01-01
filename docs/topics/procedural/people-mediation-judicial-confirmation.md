# 司法确认、强制执行申请与确认无效后的救济：人民调解法第33条

[English](../../en/topics/procedural/people-mediation-judicial-confirmation.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/JudicialConfirmation.lean) · [映射分片](../../mapping/procedural/people-mediation-judicial-confirmation.md)

《人民调解法》第33条规定三十日内共同申请司法确认、法院及时审查依法确认效力、确认有效后一方拒绝或未全部履行时对方可申请强制执行，以及确认无效后的变更新协议或诉讼救济。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：必要判断、申请、审查确认、拒绝履行及救济途径的具体认定；“可以”为授权性规范。

## 模型核到的边界

- **第33条第1款前段**：双方认为必要 ∧ 三十日内（`daysSinceAgreementEffective ≤ 30`）∧ 共同申请。
- **第33条第1款后段**：法院及时审查并依法确认效力。
- **第33条第2款**：未确认有效 ∨ 无拒绝或未全部履行情形 ∨ 对方可申请强制执行。
- **第33条第3款**：未确认无效 ∨ 可通过人民调解变更或达成新协议或提起诉讼。

## 算例与边界

- 三十日边界：第30日成立，第31日不成立；条件式与析取式边界按三值语义展开。

## 待法学复核的问题

1. **“三十日内”**：起算日与期间计算（按日数 ≤ 30 建模，边界待核）。
2. **“未全部履行”**：部分履行认定。
3. **“确认无效”**：无效确认程序与溯及力。

## 范围与验证

- 模型证明的是第33条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.JudicialConfirmation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/JudicialConfirmation.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

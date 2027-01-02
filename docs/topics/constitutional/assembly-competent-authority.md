# 主管机关的确定：集会游行示威法第6条

[English](../../en/topics/constitutional/assembly-competent-authority.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/Assembly/CompetentAuthority.lean) · [映射分片](../../mapping/constitutional/assembly-competent-authority.md)

《集会游行示威法》第6条规定集会、游行、示威的主管机关一般为举行地的市、县公安局、城市公安分局；路线跨区县的为共同上一级公安机关。

## 法源与范围

- 《中华人民共和国集会游行示威法》（cn_02_015，2009-08-27 修正并施行）。
- 分句建模，共用第6条完整引文。
- 未纳入：举行地辖区、路线经过区县及共同上一级公安机关的具体认定。

## 模型核到的边界

- **一般情形**：举行地属市、县公安局或者城市公安分局 ∧ 该机关为主管机关。
- **跨区县情形**：路线经过两个以上区、县 ∧ 主管机关为共同上一级公安机关。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“市、县公安局、城市公安分局”**：现行公安机关设置对应。
2. **“共同上一级公安机关”**：共同上级的确定规则。

## 范围与验证

- 模型证明的是第6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.Assembly.CompetentAuthority`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/Assembly/CompetentAuthority.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

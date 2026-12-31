# 减刑建议、法院裁定期限与送达抄送：社区矫正法第33条

[English](../../en/topics/procedural/community-corrections-commutation-procedure.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/CommutationProcedure.lean) · [映射分片](../../mapping/procedural/community-corrections-commutation-procedure.md)

《社区矫正法》第33条规定：社区矫正对象符合刑法规定的减刑条件的，社区矫正机构应当向社区矫正执行地的中级以上人民法院提出减刑建议，并将减刑建议书抄送同级人民检察院。人民法院应当在收到社区矫正机构的减刑建议书后三十日内作出裁定，并将裁定书送达社区矫正机构，同时抄送人民检察院、公安机关。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）；辅助第99条（以内包括本数）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“符合刑法规定的减刑条件”“社区矫正执行地的中级以上人民法院”“同级人民检察院”“收到……后”的认定。

## 模型核到的边界

- **第33条第一款**：符合减刑条件 ∧ 向执行地中级以上法院提出建议 ∧ 抄送同级检察院。
- **第33条第二款（期限）**：收到建议书后 ≤ 30 日内作出裁定（含第30日）。
- **第33条第二款（送达抄送）**：作出裁定 ∧ 送达社区矫正机构 ∧ 抄送检察院、公安机关。

## 算例与边界

- 期限边界：29/30 成立，31 否定。

## 待法学复核的问题

1. **“符合刑法规定的减刑条件”**：与刑法第78条的衔接。
2. **“收到……后”**：起算。
3. **“送达”“同时抄送”**：形式。

## 范围与验证

- 模型证明的是第33条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.CommutationProcedure`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.CommutationProcedure.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

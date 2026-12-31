# 工作人员和其他国家工作人员违法行为与处分、刑事责任：社区矫正法第61条

[English](../../en/topics/procedural/community-corrections-official-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/OfficialLiability.lean) · [映射分片](../../mapping/procedural/community-corrections-official-liability.md)

《社区矫正法》第61条规定：社区矫正机构工作人员和其他国家工作人员有下列行为之一的，应当给予处分；构成犯罪的，依法追究刑事责任：（一）利用职务或者工作便利索取、收受贿赂的；（二）不履行法定职责的；（三）体罚、虐待社区矫正对象，或者违反法律规定限制或者变相限制社区矫正对象的人身自由的；（四）泄露社区矫正工作秘密或者其他依法应当保密的信息的；（五）对依法申诉、控告或者检举的社区矫正对象进行打击报复的；（六）有其他违纪违法行为的。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：各项列举行为的具体认定。

## 模型核到的边界

- **第61条（处分）**：工作人员/其他国家工作人员 ∧ 列举行为之一 ∧ 给予处分。
- **第61条（刑事责任）**：工作人员/其他国家工作人员 ∧ 列举行为之一 ∧ 构成犯罪 ∧ 依法追究刑事责任。
- **第61条（列举行为）**：行为（一）至（六）择一。

## 算例与边界

- 列举行为择一；处分、刑责为合取。

## 待法学复核的问题

1. **“其他国家工作人员”**：范围。
2. **“其他违纪违法行为”**：兜底项范围。
3. **“处分”**：种类与程序。

## 范围与验证

- 模型证明的是第61条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.OfficialLiability.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

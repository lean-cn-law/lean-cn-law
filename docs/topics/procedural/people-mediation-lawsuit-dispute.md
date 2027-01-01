# 就调解协议履行或内容发生争议的起诉权：人民调解法第32条

[English](../../en/topics/procedural/people-mediation-lawsuit-dispute.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/PeopleMediation/LawsuitOnAgreementDispute.lean) · [映射分片](../../mapping/procedural/people-mediation-lawsuit-dispute.md)

《人民调解法》第32条规定达成调解协议后当事人就履行或内容发生争议的，一方可以向人民法院起诉。

## 法源与范围

- 《中华人民共和国人民调解法》（cn_09_009，2010-08-28 通过，2011-01-01 施行）。
- 与既有 `PeopleMediation` 模块不重复；采用集中版本族 `mediationFamily`。
- 未纳入：履行或内容争议及起诉权的具体认定。

## 模型核到的边界

- **第32条**：未发生履行或内容争议 ∨ 一方可向人民法院起诉。

## 算例与边界

- 无争议或争议且可起诉时成立；争议且不可起诉时否定；争议未定且不可起诉时未定。

## 待法学复核的问题

1. **“发生争议”**：争议认定与范围。
2. **“一方当事人”**：原告资格。

## 范围与验证

- 模型证明的是第32条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.PeopleMediation.LawsuitOnAgreementDispute`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Procedural/PeopleMediation/LawsuitOnAgreementDispute.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

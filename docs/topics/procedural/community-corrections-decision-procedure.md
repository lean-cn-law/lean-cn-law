# 决定的条件、程序与教育告知义务：社区矫正法第19条

[English](../../en/topics/procedural/community-corrections-decision-procedure.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/DecisionProcedure.lean) · [映射分片](../../mapping/procedural/community-corrections-decision-procedure.md)

《社区矫正法》第19条规定：社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行，应当按照刑法、刑事诉讼法等法律规定的条件和程序进行。社区矫正决定机关应当对社区矫正对象进行教育，告知其在社区矫正期间应当遵守的规定以及违反规定的法律后果，责令其按时报到。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“按照刑法、刑事诉讼法等法律规定的条件和程序”“社区矫正期间应当遵守的规定”“违反规定的法律后果”“按时报到”的认定。

## 模型核到的边界

- **第19条第一款**：（判处管制 ∨ 宣告缓刑 ∨ 裁定假释 ∨ 决定或者批准暂予监外执行）∧ 按照刑法、刑事诉讼法等法律规定的条件和程序进行 → 要求成立。
- **第19条第二款**：对社区矫正对象进行教育 ∧ 告知其应当遵守的规定以及违反规定的法律后果 ∧ 责令其按时报到 → 要求成立。

## 算例与边界

- 第一款：四类决定任一成立且程序要件成立 → 成立；均否定 → 否定；程序要件否定 → 否定。
- 第二款：三要件合取。

## 待法学复核的问题

1. **“按照刑法、刑事诉讼法等法律规定的条件和程序”**：与刑法、刑诉法的衔接。
2. **“社区矫正期间应当遵守的规定”**：范围。
3. **“违反规定的法律后果”**：告知的内容。
4. **“按时报到”**：时限与方式。

## 范围与验证

- 模型证明的是第19条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.DecisionProcedure`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.DecisionProcedure.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

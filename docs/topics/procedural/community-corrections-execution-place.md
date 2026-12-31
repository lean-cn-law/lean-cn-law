# 社区矫正执行地的确定：社区矫正法第17条

[English](../../en/topics/procedural/community-corrections-execution-place.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/ExecutionPlace.lean) · [映射分片](../../mapping/procedural/community-corrections-execution-place.md)

《社区矫正法》第17条规定：社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行时应当确定社区矫正执行地。社区矫正执行地为社区矫正对象的居住地。社区矫正对象在多个地方居住的，可以确定经常居住地为执行地。社区矫正对象的居住地、经常居住地无法确定或者不适宜执行社区矫正的，社区矫正决定机关应当根据有利于社区矫正对象接受矫正、更好地融入社会的原则，确定执行地。本法所称社区矫正决定机关，是指依法判处管制、宣告缓刑、裁定假释、决定暂予监外执行的人民法院和依法批准暂予监外执行的监狱管理机关、公安机关。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“居住地”“经常居住地”“多个地方居住”“不适宜执行社区矫正”“有利于社区矫正对象接受矫正、更好地融入社会的原则”“人民法院”“监狱管理机关”“公安机关”的认定。

## 模型核到的边界

- **第17条第一款**：四类决定择一与确定执行地义务的合取。
- **第17条第二款**：有居住地 ∨ （在多个地方居住 ∧ 有经常居住地）→ 执行地资格。
- **第17条第三款**：无法确定或者不适宜时按有利于原则确定执行地的三要件合取。
- **第17条第四款**：法院 ∨ 监狱管理机关 ∨ 公安机关 → 属于社区矫正决定机关。

## 算例与边界

- 第一款：四类决定任一成立且确定执行地 → 成立。
- 第二款：有居住地 → 成立；无居住地但在多地居住且有经常居住地 → 成立；否则否定。
- 第三款、第四款：见各定理与算例。

## 待法学复核的问题

1. **“居住地”“经常居住地”**：认定标准。
2. **“不适宜执行社区矫正”**：认定。
3. **“有利于社区矫正对象接受矫正、更好地融入社会的原则”**：适用。
4. **第四款与第8条主管部门、第9条机构的关系**。

## 范围与验证

- 模型证明的是第17条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.ExecutionPlace`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.ExecutionPlace.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

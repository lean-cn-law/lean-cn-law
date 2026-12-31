# 拘役的执行与每月回家的天数：刑法第43条的天数区间

[English](../../en/topics/criminal/criminal-detention-home-visit-days.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/DetentionHomeVisitDaysCrime.lean) · [映射分片](../../mapping/criminal/criminal-detention-home-visit-days.md)

《刑法》第43条规定：被判处拘役的犯罪分子，由公安机关就近执行。在执行期间，被判处拘役的犯罪分子每月可以回家一天至两天；参加劳动的，可以酌量发给报酬。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四十三条。
- 与既有总则模块不重复。
- 未纳入：是否准许回家（“可以”）的裁量、参加劳动酌量发给报酬、由公安机关就近执行的执行机关安排，第42条拘役期限与第44条刑期折抵。

## 模型核到的边界

- **第43条第二款（每月回家天数）**：被判处拘役的犯罪分子每月回家的天数须在 1 至 2 天之间（含本数）。

## 算例与边界

- 天数边界：0 天否定、1 与 2 天成立、3 天否定。

## 待法学复核的问题

1. **“一天至两天”**：是否仅指获准回家的天数区间。
2. **“可以回家”的裁量**：批准条件与程序（不在本模型）。
3. **“酌量发给报酬”**：标准（不在本模型）。

## 范围与验证

- 模型证明的是第43条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DetentionHomeVisitDaysCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DetentionHomeVisitDaysCrime.lean --check-downstream`：生成 8 个候选（8 有效、0 无效），拦截 8/8，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

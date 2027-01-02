# 管制期间应当遵守的规定：刑法第39条的五项义务

[English](../../en/topics/criminal/criminal-public-surveillance-duties.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceDutiesCrime.lean) · [映射分片](../../mapping/criminal/criminal-public-surveillance-duties.md)

《刑法》第39条规定：被判处管制的犯罪分子，在执行期间，应当遵守下列规定：（一）遵守法律、行政法规，服从监督；（二）未经执行机关批准，不得行使言论、出版、集会、结社、游行、示威自由的权利；（三）按照执行机关规定报告自己的活动情况；（四）遵守执行机关关于会客的规定；（五）离开所居住的市、县或者迁居，应当报经执行机关批准。对于被判处管制的犯罪分子，在劳动中应当同工同酬。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十九条。
- 与既有总则模块不重复。
- 未纳入：“遵守法律、行政法规，服从监督”“未经执行机关批准不得行使……自由权利”“报告活动情况”“关于会客的规定”“离开所居住的市、县或者迁居报经批准”的认定，同工同酬（第二款），执行机关的具体机构，违反规定的后果与第38条管制期限。

## 模型核到的边界

- **第39条（管制期间五项义务）**：同时遵守第（一）至（五）项规定的 → 第39条要求获得满足。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“执行机关”**：具体机构与权限。
2. **“关于会客的规定”**：内容与范围。
3. **“同工同酬”**：第二款的执行（不在本模型）。
4. **违反规定的后果**：不在本模型。

## 范围与验证

- 模型证明的是第39条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicSurveillanceDutiesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicSurveillanceDutiesCrime.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

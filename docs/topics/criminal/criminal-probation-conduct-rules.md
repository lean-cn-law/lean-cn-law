# 缓刑应遵守的规定：刑法第75条的四项义务

[English](../../en/topics/criminal/criminal-probation-conduct-rules.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProbationConductRulesCrime.lean) · [映射分片](../../mapping/criminal/criminal-probation-conduct-rules.md)

《刑法》第75条规定：被宣告缓刑的犯罪分子，应当遵守下列规定：（一）遵守法律、行政法规，服从监督；（二）按照考察机关的规定报告自己的活动情况；（三）遵守考察机关关于会客的规定；（四）离开所居住的市、县或者迁居，应当报经考察机关批准。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十五条。
- 与既有总则模块不重复。
- 未纳入：“遵守法律、行政法规，服从监督”“按照考察机关的规定报告自己的活动情况”“关于会客的规定”“离开所居住的市、县或者迁居，报经考察机关批准”的认定，违反规定的后果（第77条第二款撤销缓刑）。

## 模型核到的边界

- **第75条（缓刑应遵守的规定）**：同时遵守第（一）至（四）项规定的 → 第75条要求获得满足。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“考察机关”**：范围。
2. **“关于会客的规定”**：内容与范围。
3. **“离开所居住的市、县或者迁居”**：范围。
4. **违反规定的后果**：第77条第二款（不在本模型）。

## 范围与验证

- 模型证明的是第75条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationConductRulesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationConductRulesCrime.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

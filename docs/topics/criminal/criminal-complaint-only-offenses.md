# 告诉才处理：刑法第98条的两档划分与例外

[English](../../en/topics/criminal/criminal-complaint-only-offenses.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ComplaintOnlyOffensesCrime.lean) · [映射分片](../../mapping/criminal/criminal-complaint-only-offenses.md)

《刑法》第98条规定：本法所称告诉才处理，是指被害人告诉才处理。如果被害人因受强制、威吓无法告诉的，人民检察院和被害人的近亲属也可以告诉。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十八条。
- 与既有总则模块不重复。
- 未纳入：“被害人告诉”“因受强制、威吓无法告诉”“人民检察院和被害人的近亲属”的认定，“也可以告诉”的裁量。

## 模型核到的边界

- **第98条第一款（告诉才处理的两档划分）**：属于告诉才处理的犯罪 ∧ 被害人告诉 → 因被害人告诉而处理；被害人未告诉 → 不因被害人告诉而处理；两档互斥。
- **第98条第二款（其他告诉主体）**：被害人因受强制、威吓 ∧ 无法告诉 → 人民检察院和被害人的近亲属也可以告诉。

## 算例与边界

- 第一款：属于告诉才处理且被害人告诉 → 第一档成立、第二档否定；被害人未告诉 → 第二档成立；被害人是否告诉未定 → 两档均为未定。
- 第二款：二要件均成立 → 成立；任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定。

## 待法学复核的问题

1. **“被害人告诉”**：形式与撤回。
2. **“因受强制、威吓无法告诉”**：认定标准。
3. **“近亲属”**：范围。
4. **“也可以告诉”的裁量**：标准（不在本模型）。

## 范围与验证

- 模型证明的是第98条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ComplaintOnlyOffensesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ComplaintOnlyOffensesCrime.lean --check-downstream`：生成 19 个候选（19 有效、0 无效），拦截 19/19，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

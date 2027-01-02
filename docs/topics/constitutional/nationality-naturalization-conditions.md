# 外国人加入中国国籍的条件：国籍法第7条

[English](../../en/topics/constitutional/nationality-naturalization-conditions.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/PublicOffice/NationalityNaturalizationConditions.lean) · [映射分片](../../mapping/constitutional/nationality-naturalization-conditions.md)

《国籍法》第7条规定：外国人或无国籍人，愿意遵守中国宪法和法律，并具有下列条件之一的，可以经申请批准加入中国国籍：一、中国人的近亲属；二、定居在中国的；三、有其它正当理由。

## 法源与范围

- 《中华人民共和国国籍法》（cn_02_005，1980-09-10 公布施行）。
- 与既有 `Nationality` 模块不重复。
- 未纳入：外国人身份、遵守意愿、亲属/定居等三条件与批准的具体认定。

## 模型核到的边界

- **第7条**：外国人或无国籍人 ∧ 愿意遵守中国宪法和法律 ∧ 三条件之一 ∧ 申请获批。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“其它正当理由”**：兜底范围。
2. **“近亲属”**：亲属范围依据。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.PublicOffice.NationalityNaturalizationConditions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/PublicOffice/NationalityNaturalizationConditions.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

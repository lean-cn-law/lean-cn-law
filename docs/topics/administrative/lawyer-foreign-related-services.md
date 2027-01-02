# 涉外法律服务业：律师法第7条

[English](../../en/topics/administrative/lawyer-foreign-related-services.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/ForeignRelatedLegalServices.lean) · [映射分片](../../mapping/administrative/lawyer-foreign-related-services.md)

《律师法》第7条规定：国家积极发展涉外法律服务业，加强涉外律师人才培养，支持律师事务所提升涉外法律服务能力水平，鼓励律师行业加强国际交流合作，维护当事人的合法权益，服务高质量发展和高水平对外开放。

## 法源与范围

- 《中华人民共和国律师法》（cn_04_027，2026-08-28 第四次修正，2026-09-01 施行）。
- 与既有 `LawyersAndNotarization` 模块不重复。
- 未纳入：各项举措与目标的具体认定。

## 模型核到的边界

- **第7条**：发展涉外法律服务业 ∧ 培养涉外律师人才 ∧ 支持律所提升能力 ∧ 鼓励国际交流合作 ∧ 维护当事人合法权益 ∧ 服务高质量发展和高水平对外开放。

## 算例与边界

- 六要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“涉外律师人才”**：培养标准与认定。
2. **“涉外法律服务能力水平”**：评价指标。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.LawyersAndNotarization.ForeignRelatedLegalServices`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.LawyersAndNotarization.ForeignRelatedLegalServices.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 不受追诉期限限制的情形：刑法第88条的构成要件

[English](../../en/topics/criminal/criminal-limitation-exemption.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/LimitationExemptionCrime.lean) · [映射分片](../../mapping/criminal/criminal-limitation-exemption.md)

《刑法》第88条规定：在人民检察院、公安机关、国家安全机关立案侦查或者在人民法院受理案件以后，逃避侦查或者审判的，不受追诉期限的限制。被害人在追诉期限内提出控告，人民法院、人民检察院、公安机关应当立案而不予立案的，不受追诉期限的限制。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十八条。
- 与既有总则模块不重复。
- 未纳入：“立案侦查”“受理案件”“逃避侦查或者审判”“追诉期限内”“应当立案而不予立案”的认定，第87条追诉期限本身、第89条追诉期限起算与中断。

## 模型核到的边界

- **第88条第一款（逃避侦查或者审判）**：（立案侦查或者受理案件以后） ∧ 逃避侦查或者审判 → 不受追诉期限的限制。
- **第88条第二款（被害人控告而不予立案）**：被害人在追诉期限内提出控告 ∧ 应当立案而不予立案 → 不受追诉期限的限制。

## 算例与边界

- 第一款：在立案或者受理以后且逃避侦查或者审判 → 成立；任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定。
- 第二款：被害人在追诉期限内提出控告且应当立案而不予立案 → 成立；任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定。

## 待法学复核的问题

1. **“立案侦查”“受理案件”**：时点与范围。
2. **“逃避侦查或者审判”**：行为形式。
3. **“被害人在追诉期限内提出控告”**：范围。
4. **“应当立案而不予立案”**：认定标准。

## 范围与验证

- 模型证明的是第88条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationExemptionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationExemptionCrime.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

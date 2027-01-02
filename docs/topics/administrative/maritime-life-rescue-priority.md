# 生命救助权利与优先：海上交通安全法第66条

[English](../../en/topics/administrative/maritime-life-rescue-priority.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/MaritimeTraffic/SearchRescueRightsAndDuties.lean) · [映射分片](../../mapping/administrative/maritime-life-rescue-priority.md)

《海上交通安全法》第66条规定：海上遇险人员依法享有获得生命救助的权利。生命救助优先于环境和财产救助。

## 法源与范围

- 《中华人民共和国海上交通安全法》（cn_04_005，2021-04-29 修订，2021-09-01 施行）。
- 与既有 `MaritimeTraffic` 模块不重复。
- 未纳入：遇险人员生命救助权利与救助优先顺位的具体认定。

## 模型核到的边界

- **第66条**：海上遇险人员依法享有生命救助权利 ∧ 生命救助优先于环境和财产救助。

## 算例与边界

- 两要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“优先于”**：救助资源冲突时的顺位适用。
2. **“权利”**：救助请求对象与救济。

## 范围与验证

- 模型证明的是第66条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.MaritimeTraffic.SearchRescueRightsAndDuties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/MaritimeTraffic/SearchRescueRightsAndDuties.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

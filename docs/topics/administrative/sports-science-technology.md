# 体育科学技术：体育法第12条

[English](../../en/topics/administrative/sports-science-technology.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/ScienceTechnology.lean) · [映射分片](../../mapping/administrative/sports-science-technology.md)

《体育法》第12条规定：国家支持体育科学研究和技术创新，培养体育科技人才，推广应用体育科学技术成果，提高体育科学技术水平。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：各项举措及科技水平的具体认定。

## 模型核到的边界

- **第12条**：支持体育科学研究和技术创新 ∧ 培养体育科技人才 ∧ 推广应用体育科学技术成果 ∧ 提高体育科学技术水平。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“体育科学技术成果”**：成果认定与推广方式。
2. **“提高体育科学技术水平”**：衡量标准。

## 范围与验证

- 模型证明的是第12条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.ScienceTechnology`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.ScienceTechnology.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

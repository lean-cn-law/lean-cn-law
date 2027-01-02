# 规划纳入、财政预算与区域扶持：非物质文化遗产法第6条

[English](../../en/topics/administrative/intangible-heritage-planning-support.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/PlanningAndFiscalSupport.lean) · [映射分片](../../mapping/administrative/intangible-heritage-planning-support.md)

《非物质文化遗产法》第6条规定县级以上人民政府将非遗保护保存工作纳入本级规划并列入预算，以及国家扶持民族地区、边远地区、贫困地区的保护保存工作。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 分款建模，彼此不重复。
- 未纳入：政府层级、规划预算、地区类别及扶持的具体认定。

## 模型核到的边界

- **第6条第1款**：县级以上人民政府 ∧ 纳入规划 ∧ 经费列入预算。
- **第6条第2款**：民族地区、边远地区、贫困地区 ∧ 国家扶持其保护保存工作。

## 算例与边界

- 第1款三要件、第2款两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“贫困地区”**：现行标准与范围。
2. **“扶持”**：财政、项目与人才措施。

## 范围与验证

- 模型证明的是第6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.PlanningAndFiscalSupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/PlanningAndFiscalSupport.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

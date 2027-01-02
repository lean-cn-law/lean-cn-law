# 文化主管部门与有关部门职责：非物质文化遗产法第7条

[English](../../en/topics/administrative/intangible-heritage-responsible-departments.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/ResponsibleDepartments.lean) · [映射分片](../../mapping/administrative/intangible-heritage-responsible-departments.md)

《非物质文化遗产法》第7条规定国务院及地方文化主管部门的保护保存职责，以及县级以上人民政府其他有关部门在各自职责范围内的职责。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 分款建模，彼此不重复。
- 未纳入：主管部门范围、职责范围及具体事项的认定。

## 模型核到的边界

- **第7条第1款**：国务院文化主管部门负责全国 ∧ 县级以上地方文化主管部门负责本行政区域。
- **第7条第2款**：县级以上人民政府其他有关部门 ∧ 在各自职责范围内负责有关工作。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“国务院文化主管部门”**：现行机构名称与职权。
2. **“其他有关部门”**：部门范围与职责分工。

## 范围与验证

- 模型证明的是第7条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ResponsibleDepartments`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ResponsibleDepartments.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

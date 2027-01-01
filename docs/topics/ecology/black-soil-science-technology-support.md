# 黑土地保护科技支撑：黑土地保护法第11条

[English](../../en/topics/ecology/black-soil-science-technology-support.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/ScienceAndTechnologySupport.lean) · [映射分片](../../mapping/ecology/black-soil-science-technology-support.md)

《黑土地保护法》第11条分四款规定科技支撑、技术培训指导、鼓励技术服务和国际合作交流。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：科技支撑、培训指导、技术服务及国际合作的具体认定。

## 模型核到的边界

- **第11条第1款**：加强科技支撑能力建设 ∧ 科技创新重点支持 ∧ 鼓励高等学校科研机构农技推广机构协同攻关 ∧ 县级以上政府鼓励支持科研成果推广应用。
- **第11条第2款**：技术培训 ∧ 指导服务。
- **第11条第3款**：鼓励企业、高校、职业学校、科研机构、社会团体、合作社、社会化服务组织、农业科技人员等开展技术服务 ∧ 技术服务与黑土地保护相关。
- **第11条第4款**：支持国际合作 ∧ 支持国际交流。

## 算例与边界

- 各款所列事项全部成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“重点支持领域”**：科技创新支持方式与财政科技投入衔接。
2. **第3款鼓励性规范**：各类主体开展技术服务是否享有政策优惠。

## 范围与验证

- 模型证明的是第11条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.ScienceAndTechnologySupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/ScienceAndTechnologySupport.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 知识产权与其他法律行政法规的衔接：非物质文化遗产法第44条

[English](../../en/topics/administrative/intangible-heritage-ip-other-laws.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/IntellectualPropertyAndOtherLaws.lean) · [映射分片](../../mapping/administrative/intangible-heritage-ip-other-laws.md)

《非物质文化遗产法》第44条规定使用非物质文化遗产涉及知识产权的适用有关法律行政法规，传统医药、传统工艺美术等保护其他法律行政法规另有规定的依照其规定。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 分款建模，彼此不重复。
- 未纳入：各项事实与法律概念的具体认定。

## 模型核到的边界

- **第44条第1款**：使用非遗涉及知识产权 ∧ 适用有关法律行政法规。
- **第44条第2款**：传统医药、传统工艺美术等保护 ∧ 其他法律行政法规另有规定 ∧ 依照其规定。

## 算例与边界

- 第1款两要件、第2款三要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“涉及知识产权”**：非遗与知识产权客体交叉范围。
2. **“其他法律、行政法规另有规定”**：特别法优先的适用。

## 范围与验证

- 模型证明的是第44条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.IntellectualPropertyAndOtherLaws`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/IntellectualPropertyAndOtherLaws.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

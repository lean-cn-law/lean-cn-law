# 保护原则与导向：非物质文化遗产法第4条

[English](../../en/topics/administrative/intangible-heritage-protection-principles.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/ProtectionPrinciples.lean) · [映射分片](../../mapping/administrative/intangible-heritage-protection-principles.md)

《非物质文化遗产法》第4条规定保护非物质文化遗产应注重真实性、整体性和传承性，并有利于文化认同、国家统一民族团结及社会和谐可持续发展。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 与既有 `IntangibleHeritage` 模块不重复。
- 未纳入：各项原则与导向的具体认定。

## 模型核到的边界

- **第4条**：注重真实性、整体性和传承性 ∧ 有利于文化认同 ∧ 有利于国家统一民族团结 ∧ 有利于社会和谐可持续发展。

## 算例与边界

- 四要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“真实性、整体性和传承性”**：三项原则的内涵与冲突协调。
2. **“社会和谐和可持续发展”**：导向条款的规范效力。

## 范围与验证

- 模型证明的是第4条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.ProtectionPrinciples`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/ProtectionPrinciples.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

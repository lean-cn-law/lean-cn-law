# 地方代表性项目名录建立办法：非物质文化遗产法第43条

[English](../../en/topics/administrative/intangible-heritage-local-lists.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/LocalRepresentativeItemLists.lean) · [映射分片](../../mapping/administrative/intangible-heritage-local-lists.md)

《非物质文化遗产法》第43条规定建立地方非物质文化遗产代表性项目名录的办法，由省、自治区、直辖市参照本法有关规定制定。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 与既有 `IntangibleHeritage` 模块不重复。
- 未纳入：制定主体及“参照本法有关规定”的具体认定。

## 模型核到的边界

- **第43条**：省、自治区、直辖市制定办法 ∧ 参照本法有关规定。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“参照本法有关规定”**：参照与适用的区别。
2. **制定主体**：省级人民政府还是人大常委会。

## 范围与验证

- 模型证明的是第43条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.LocalRepresentativeItemLists`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/LocalRepresentativeItemLists.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

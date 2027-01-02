# 英雄烈士事迹精神地位、国家职责与社会崇尚：英雄烈士保护法第3条

[English](../../en/topics/constitutional/heroes-martyrs-status-duties.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/LegalStatusAndStateDuties.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-status-duties.md)

《英雄烈士保护法》第3条规定英雄烈士事迹精神的历史记忆与价值观地位、国家保护宣传教育职责及全社会崇尚学习捍卫。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：历史记忆、价值观体现、国家职责及社会崇尚的具体认定。

## 模型核到的边界

- **第1款**：共同历史记忆 ∧ 社会主义核心价值观重要体现。
- **第2款**：保护 ∧ 褒扬纪念 ∧ 宣传教育 ∧ 维护尊严合法权益。
- **第3款**：崇尚 ∧ 学习 ∧ 捍卫。

## 算例与边界

- 各款合取全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“国家保护英雄烈士”**：保护义务主体与方式。
2. **“全社会都应当崇尚、学习、捍卫”**：倡导性规范与义务属性的区分。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.LegalStatusAndStateDuties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/LegalStatusAndStateDuties.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

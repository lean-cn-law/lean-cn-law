# 主犯与犯罪集团：刑法第26条的成立要件与处罚范围

[English](../../en/topics/criminal/criminal-principal-offender.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PrincipalOffenderCrime.lean) · [映射分片](../../mapping/criminal/criminal-principal-offender.md)

《刑法》第26条规定：组织、领导犯罪集团进行犯罪活动的或者在共同犯罪中起主要作用的，是主犯。三人以上为共同实施犯罪而组成的较为固定的犯罪组织，是犯罪集团。对组织、领导犯罪集团的首要分子，按照集团所犯的全部罪行处罚。对于第三款规定以外的主犯，应当按照其所参与的或者组织、指挥的全部犯罪处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二十六条。
- 与既有总则模块不重复。
- 未纳入：“组织、领导犯罪集团”“在共同犯罪中起主要作用”“较为固定的犯罪组织”“全部罪行”的认定，第27条至第29条（从犯、胁从犯、教唆犯），数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第26条第一款（主犯）**：组织、领导犯罪集团进行犯罪活动 ∨ 在共同犯罪中起主要作用 → 主犯成立。
- **第26条第二款（犯罪集团）**：成员三人以上 ∧ 为共同实施犯罪而组成 ∧ 较为固定的犯罪组织 → 犯罪集团成立。
- **第26条第三、四款（处罚范围）**：组织、领导犯罪集团的首要分子 → 按照集团所犯的全部罪行处罚；第三款规定以外的主犯 → 按照其所参与的或者组织、指挥的全部犯罪处罚；两档互斥。

## 算例与边界

- 主犯：两类之一成立 → 主犯成立；均否定 → 否定；一项未定、另一项否定 → 未定。
- 犯罪集团：2 人否定、3 人与 4 人成立（其余要件成立时）；任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定。
- 处罚范围：是首要分子 → 第一档成立、第二档否定；是主犯但不是首要分子 → 第二档成立；是否首要分子未定 → 两档均未定。

## 待法学复核的问题

1. **“在共同犯罪中起主要作用”**：认定标准。
2. **“较为固定的犯罪组织”**：认定标准。
3. **“全部罪行”**与“参与或者组织、指挥的全部犯罪”：范围与第69条数罪并罚的衔接。
4. **第27条至第29条**（从犯、胁从犯、教唆犯）：不在本模型。

## 范围与验证

- 模型证明的是第26条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrincipalOffenderCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrincipalOffenderCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

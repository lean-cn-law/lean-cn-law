# 会员、团体会员、志愿服务与青少年工作：红十字会法第3条

[English](../../en/topics/social/red-cross-membership-volunteers.md) · [Lean 模型](../../../CnLaw/Semantics/Social/RedCrossSociety/MembershipAndVolunteers.lean) · [映射分片](../../mapping/social/red-cross-membership-volunteers.md)

《红十字会法》第3条规定个人会员、团体会员、国家鼓励志愿服务及支持学校红十字青少年工作。

## 法源与范围

- 《中华人民共和国红十字会法》（cn_06_009，2017-02-24 修订，2017-05-08 施行）。
- 分四款建模，彼此不重复。
- 未纳入：各项具体认定；“可以自愿参加”“可以成为”为裁量性规范。

## 模型核到的边界

- **第3条第1款**：中国公民 ∧ 承认章程并缴纳会费 ∧ 自愿参加。
- **第3条第2款**：企业、事业单位及有关团体 ∧ 通过申请 ∧ 成为团体会员。
- **第3条第3款**：国家鼓励自然人、法人以及其他组织参与红十字志愿服务。
- **第3条第4款**：国家支持在学校开展红十字青少年工作。

## 算例与边界

- 第1、2款为三要件合取；第3、4款为单一要件。
- 全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“不分民族、种族、性别、职业、宗教信仰、教育程度”**：反歧视原则在会员资格中的效力。
2. **“团体会员”**：申请与批准程序。
3. **“红十字青少年工作”**：学校开展形式。

## 范围与验证

- 模型证明的是第3条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.RedCrossSociety.MembershipAndVolunteers`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/RedCrossSociety/MembershipAndVolunteers.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

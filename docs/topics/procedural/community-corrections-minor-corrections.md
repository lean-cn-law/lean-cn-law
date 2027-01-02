# 未成年社区矫正对象的针对性矫正措施：社区矫正法第52条

[English](../../en/topics/procedural/community-corrections-minor-corrections.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/MinorCorrections.lean) · [映射分片](../../mapping/procedural/community-corrections-minor-corrections.md)

《社区矫正法》第52条规定：社区矫正机构应当根据未成年社区矫正对象的年龄、心理特点、发育需要、成长经历、犯罪原因、家庭监护教育条件等情况，采取针对性的矫正措施。社区矫正机构为未成年社区矫正对象确定矫正小组，应当吸收熟悉未成年人身心特点的人员参加。对未成年人的社区矫正，应当与成年人分别进行。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“未成年社区矫正对象”“相关情况”“针对性的矫正措施”“熟悉未成年人身心特点的人员”“分别进行”的认定。

## 模型核到的边界

- **第52条第一款**：根据未成年对象相关情况 ∧ 采取针对性矫正措施。
- **第52条第二款**：为未成年对象确定矫正小组 ∧ 吸收熟悉未成年人身心特点的人员参加。
- **第52条第三款**：对未成年人的社区矫正 ∧ 与成年人分别进行。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“未成年社区矫正对象”**：年龄与认定。
2. **“针对性的矫正措施”**：内容。
3. **“分别进行”**：形式。

## 范围与验证

- 模型证明的是第52条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.MinorCorrections`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.MinorCorrections.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

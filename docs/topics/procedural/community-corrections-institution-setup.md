# 社区矫正机构的设置、审批与司法所委托：社区矫正法第9条

[English](../../en/topics/procedural/community-corrections-institution-setup.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/InstitutionSetup.lean) · [映射分片](../../mapping/procedural/community-corrections-institution-setup.md)

《社区矫正法》第9条规定：县级以上地方人民政府根据需要设置社区矫正机构，负责社区矫正工作的具体实施。社区矫正机构的设置和撤销，由县级以上地方人民政府司法行政部门提出意见，按照规定的权限和程序审批。司法所根据社区矫正机构的委托，承担社区矫正相关工作。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“县级以上地方人民政府”“根据需要”“社区矫正机构”“规定的权限和程序”“司法所”“委托”的认定。

## 模型核到的边界

- **第9条第一款第一句**：县级以上地方人民政府根据需要 ∧ 设置社区矫正机构 ∧ 负责具体实施。
- **第9条第一款第二句**：司法行政部门提出意见 ∧ 按照规定的权限和程序审批。
- **第9条第二款**：司法所 ∧ 根据社区矫正机构的委托 ∧ 承担社区矫正相关工作。

## 算例与边界

- 各款为合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“根据需要”**：裁量。
2. **“规定的权限和程序”**：依据。
3. **“委托”**：形式与责任。

## 范围与验证

- 模型证明的是第9条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InstitutionSetup`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InstitutionSetup.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

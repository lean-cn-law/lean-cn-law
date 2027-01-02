# 教育帮扶的场所条件与人民团体协助：社区矫正法第35条

[English](../../en/topics/procedural/community-corrections-education-support.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/EducationSupport.lean) · [映射分片](../../mapping/procedural/community-corrections-education-support.md)

《社区矫正法》第35条规定：县级以上地方人民政府及其有关部门应当通过多种形式为教育帮扶社区矫正对象提供必要的场所和条件，组织动员社会力量参与教育帮扶工作。有关人民团体应当依法协助社区矫正机构做好教育帮扶工作。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“县级以上地方人民政府及其有关部门”“多种形式”“必要的场所和条件”“社会力量”“有关人民团体”的认定。

## 模型核到的边界

- **第35条第一款**：政府及部门 ∧ 提供场所和条件 ∧ 组织动员社会力量。
- **第35条第二款**：人民团体 ∧ 依法协助 ∧ 做好教育帮扶工作。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“多种形式”**：形式。
2. **“必要的场所和条件”**：标准。
3. **“有关人民团体”**：范围。

## 范围与验证

- 模型证明的是第35条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EducationSupport`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EducationSupport.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

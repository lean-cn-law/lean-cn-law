# 主管部门、有关部门与社区矫正委员会：社区矫正法第8条

[English](../../en/topics/procedural/community-corrections-administration.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/Administration.lean) · [映射分片](../../mapping/procedural/community-corrections-administration.md)

《社区矫正法》第8条规定：国务院司法行政部门主管全国的社区矫正工作。县级以上地方人民政府司法行政部门主管本行政区域内的社区矫正工作。人民法院、人民检察院、公安机关和其他有关部门依照各自职责，依法做好社区矫正工作。人民检察院依法对社区矫正工作实行法律监督。地方人民政府根据需要设立社区矫正委员会，负责统筹协调和指导本行政区域内的社区矫正工作。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“国务院司法行政部门”“县级以上地方人民政府司法行政部门”“各自职责”“法律监督”“根据需要”“统筹协调和指导”的认定。

## 模型核到的边界

- **第8条第一款**：国务院司法行政部门 ∨ 县级以上地方人民政府司法行政部门 → 主管范围。
- **第8条第二款第一句**：人民法院、人民检察院、公安机关和其他有关部门 ∧ 依照各自职责依法做好社区矫正工作。
- **第8条第二款第二句**：人民检察院 ∧ 依法对社区矫正工作实行法律监督。
- **第8条第三款**：地方人民政府根据需要 ∧ 设立社区矫正委员会 ∧ 负责统筹协调和指导本行政区域内的社区矫正工作。

## 算例与边界

- 第一款择一；第二款第一句、第二句、第三款为合取；见各定理与算例。

## 待法学复核的问题

1. **“国务院司法行政部门”“县级以上地方人民政府司法行政部门”**：层级与区域。
2. **“各自职责”**：部门分工。
3. **“法律监督”**：内容与方式。
4. **“根据需要”**：设立社区矫正委员会的裁量。

## 范围与验证

- 模型证明的是第8条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Administration`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Administration.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

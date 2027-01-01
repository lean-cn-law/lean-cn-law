# 犯罪的定义：刑法第13条与但书

[English](../../en/topics/criminal/criminal-definition-of-crime.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/DefinitionOfCrime.lean) · [映射分片](../../mapping/criminal/criminal-definition-of-crime.md)

《刑法》第13条规定：一切危害国家主权、领土完整和安全，分裂国家、颠覆人民民主专政的政权和推翻社会主义制度，破坏社会秩序和经济秩序，侵犯国有财产或者劳动群众集体所有的财产，侵犯公民私人所有的财产，侵犯公民的人身权利、民主权利和其他权利，以及其他危害社会的行为，依照法律应当受刑罚处罚的，都是犯罪，但是情节显著轻微危害不大的，不认为是犯罪。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十三条。
- 与既有模块不重复。
- 未纳入：“情节显著轻微”“危害不大”“依照法律应当受刑罚处罚”的认定，具体罪名的构成要件与第14条、第15条、第16条。

## 模型核到的边界

- **第13条（危害社会的行为七类）**：第13条所列七类之一（择一） → 属于危害社会的行为。
- **第13条（犯罪的定义）**：危害社会的行为 ∧ 依照法律应当受刑罚处罚 ∧ 不具有“情节显著轻微危害不大” → 属于犯罪。
- **第13条但书（不认为是犯罪）**：情节显著轻微 ∧ 危害不大 → 不认为是犯罪。

## 算例与边界

- 七类择一：任一成立 → 成立；七类全否定 → 否定；有未定且无成立 → 未定。
- 定义三要件合取、但书二要件合取同上。

## 待法学复核的问题

1. **“情节显著轻微危害不大”**：认定标准。
2. **“依照法律应当受刑罚处罚”**：与具体罪名法定刑的衔接。
3. **但书与第16条意外事件的关系**：留待法学复核。

## 范围与验证

- 模型证明的是第13条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DefinitionOfCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.DefinitionOfCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

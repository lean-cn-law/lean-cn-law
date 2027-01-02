# 保险公司工作人员虚假理赔：刑法第183条的构成要件与罪名转致

[English](../../en/topics/criminal/criminal-insurance-false-claims.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/InsuranceFalseClaimsCrime.lean) · [映射分片](../../mapping/criminal/criminal-insurance-false-claims.md)

《刑法》第183条规定：保险公司的工作人员利用职务上的便利，故意编造未曾发生的保险事故进行虚假理赔，骗取保险金归自己所有的，依照本法第二百七十一条的规定定罪处罚。国有保险公司工作人员和国有保险公司委派到非国有保险公司从事公务的人员有前款行为的，依照本法第三百八十二条、第三百八十三条的规定定罪处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十三条。
- 与既有模块不重复。
- 未纳入：“保险公司的工作人员”“利用职务上的便利”“故意编造未曾发生的保险事故进行虚假理赔”“骗取保险金归自己所有”“国有保险公司工作人员”“委派到非国有保险公司从事公务的人员”的认定，第271条、第382条、第383条的定量标准与量刑。

## 模型核到的边界

- **第183条第一款（构成要件）**：保险公司的工作人员 ∧ 利用职务上的便利 ∧ 故意编造未曾发生的保险事故进行虚假理赔 ∧ 骗取保险金归自己所有 → 依照第271条的规定定罪处罚。
- **第183条第二款（构成要件）**：国有保险公司工作人员和国有保险公司委派到非国有保险公司从事公务的人员 ∧ 有前款行为 → 依照第382条、第383条的规定定罪处罚。

## 算例与边界

- 第一款：四要件均成立 → 转致成立；任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定。
- 第二款：二要件均成立 → 转致成立；任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定。

## 待法学复核的问题

1. **“利用职务上的便利”**：认定标准。
2. **“故意编造未曾发生的保险事故进行虚假理赔”**：行为形式。
3. **“骗取保险金归自己所有”**：范围。
4. **“国有保险公司工作人员”“委派到非国有保险公司从事公务的人员”**：范围。

## 范围与验证

- 模型证明的是第183条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InsuranceFalseClaimsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InsuranceFalseClaimsCrime.lean --check-downstream`：生成 20 个候选（20 有效、0 无效），拦截 20/20，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

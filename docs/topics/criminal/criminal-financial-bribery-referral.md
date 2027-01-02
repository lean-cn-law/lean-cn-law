# 金融机构工作人员受贿：刑法第184条的构成要件与罪名转致

[English](../../en/topics/criminal/criminal-financial-bribery-referral.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/FinancialBriberyReferralCrime.lean) · [映射分片](../../mapping/criminal/criminal-financial-bribery-referral.md)

《刑法》第184条规定：银行或者其他金融机构的工作人员在金融业务活动中索取他人财物或者非法收受他人财物，为他人谋取利益的，或者违反国家规定，收受各种名义的回扣、手续费，归个人所有的，依照本法第一百六十三条的规定定罪处罚。国有金融机构工作人员和国有金融机构委派到非国有金融机构从事公务的人员有前款行为的，依照本法第三百八十五条、第三百八十六条的规定定罪处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百八十四条。
- 与既有模块不重复。
- 未纳入：“银行或者其他金融机构的工作人员”“金融业务活动”“索取/非法收受财物，为他人谋取利益”“收受回扣、手续费，归个人所有”“委派到非国有金融机构从事公务的人员”的认定，第163条、第385条、第386条的定量标准与量刑。

## 模型核到的边界

- **第184条第一款（构成要件）**：银行或者其他金融机构的工作人员 ∧ 在金融业务活动中 ∧ 实施索取、非法收受他人财物为他人谋取利益或者违反国家规定收受回扣、手续费归个人所有行为的 → 依照第163条的规定定罪处罚。
- **第184条第二款（构成要件）**：国有金融机构工作人员和国有金融机构委派到非国有金融机构从事公务的人员 ∧ 有前款行为 → 依照第385条、第386条的规定定罪处罚。

## 算例与边界

- 第一款：三要件均成立 → 转致成立；任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定。
- 第二款：二要件均成立 → 转致成立；任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定。

## 待法学复核的问题

1. **“在金融业务活动中”**：范围。
2. **“回扣、手续费”**：范围与“违反国家规定”的所指。
3. **“国有金融机构委派到非国有金融机构从事公务的人员”**：范围。
4. **第163条、第385条、第386条的衔接**：不在本模型。

## 范围与验证

- 模型证明的是第184条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FinancialBriberyReferralCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FinancialBriberyReferralCrime.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

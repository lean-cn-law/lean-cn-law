# 旅馆业等单位人员组织、强迫、引诱、容留、介绍卖淫：刑法第361条

[English](../../en/topics/criminal/criminal-hotel-prostitution-facilitation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/HotelProstitutionFacilitationCrime.lean) · [映射分片](../../mapping/criminal/criminal-hotel-prostitution-facilitation.md)

《刑法》第361条规定：旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员，利用本单位的条件，组织、强迫、引诱、容留、介绍他人卖淫的，依照本法第三百五十八条、第三百五十九条的规定定罪处罚。前款所列单位的主要负责人，犯前款罪的，从重处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十一条。
- 与既有模块不重复。
- 未纳入：“单位的人员”“利用本单位的条件”“组织、强迫、引诱、容留、介绍他人卖淫”“单位的主要负责人”的认定，第358条、第359条的构成要件与量刑，“从重处罚”的具体幅度。

## 模型核到的边界

- **第361条第一款（构成要件）**：旅馆业、饮食服务业、文化娱乐业、出租汽车业等单位的人员 ∧ 利用本单位的条件 ∧ 组织、强迫、引诱、容留、介绍他人卖淫 → 依照第358条、第359条的规定定罪处罚。
- **第361条第二款（主要负责人从重）**：前款所列单位的主要负责人 ∧ 犯前款罪 → 从重处罚。

## 算例与边界

- 第一款三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 转致成立。
- 第二款二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 成立。

## 待法学复核的问题

1. **“单位的人员”**：所列行业的范围。
2. **“利用本单位的条件”**：认定标准。
3. **“单位的主要负责人”**：范围。
4. **“从重处罚”的具体幅度**：留待法学复核。

## 范围与验证

- 模型证明的是第361条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HotelProstitutionFacilitationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HotelProstitutionFacilitationCrime.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 无住所外国主体在华申请专利的依据：专利法第17条

[English](../../en/topics/civil-commercial/patent-foreign-applicants.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentForeignApplicants.lean) · [映射分片](../../mapping/civil-commercial/patent-foreign-applicants.md)

《专利法》第17条规定在中国没有经常居所或者营业所的外国主体在中国申请专利的，依照协议、共同参加的国际条约或互惠原则并根据本法办理。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：经常居所、营业所、协议、国际条约及互惠原则的具体认定。

## 模型核到的边界

- **第17条**：无经常居所或营业所的外国主体在华申请专利时，须依照协议、共同参加的国际条约或互惠原则 ∧ 根据本法办理。

## 算例与边界

- 未申请视为未触发而成立；申请且两项后果均成立时成立；申请而任一后果否定时否定；未定按强克莱尼语义传播。

## 待法学复核的问题

1. **“经常居所或者营业所”**：与民法典住所、外商投资企业经营场所认定的衔接。
2. **“互惠原则”**：事实互惠还是法律互惠及认定主体。

## 范围与验证

- 模型证明的是第17条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentForeignApplicants`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentForeignApplicants.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

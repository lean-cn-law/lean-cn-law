# 献血动员组织、军队办法与无偿献血证书：献血法第6条

[English](../../en/topics/administrative/blood-donation-organization-certificates.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/BloodDonation/OrganizationAndCertificates.lean) · [映射分片](../../mapping/administrative/blood-donation-organization-certificates.md)

《献血法》第6条规定国家机关、军队、社会团体、企业事业组织、居民委员会、村民委员会的动员组织义务，现役军人献血办法的制定主体，以及无偿献血证书发放与适当补贴。

## 法源与范围

- 《中华人民共和国献血法》（cn_04_032，1997-12-29 通过，1998-10-01 施行）。
- 分款建模，彼此不重复。
- 未纳入：单位或组织类别、适龄公民、军队献血办法及证书补贴的具体认定；“可以给予适当补贴”为裁量性规范。

## 模型核到的边界

- **第6条第1款**：列举单位或组织 ∧ 动员和组织本单位或者本居住区适龄公民参加献血。
- **第6条第2款**：中国人民解放军卫生主管部门制定现役军人献血动员组织办法。
- **第6条第3款**：发给国务院卫生行政部门制作的无偿献血证书 ∧ 有关单位可以给予适当补贴。

## 算例与边界

- 第1、3款为两要件合取；第2款为单一要件。
- 全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“适龄公民”**：年龄标准是否参照献血法第2条。
2. **“适当补贴”**：补贴性质与上限。
3. **“中国人民解放军卫生主管部门”**：现行机构对应。

## 范围与验证

- 模型证明的是第6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.BloodDonation.OrganizationAndCertificates`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/BloodDonation/OrganizationAndCertificates.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

# 滥用管理公司、证券职权罪：刑法第403条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-company-securities-approval-abuse.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/CompanySecuritiesApprovalAbuseCrime.lean) · [映射分片](../../mapping/criminal/criminal-company-securities-approval-abuse.md)

《刑法》第403条共两款：第1款，国家有关主管部门的国家机关工作人员，徇私舞弊，滥用职权，对不符合法律规定条件的公司设立、登记申请或者股票、债券发行、上市申请，予以批准或者登记，致使公共财产、国家和人民利益遭受重大损失的，处五年以下有期徒刑或者拘役。第2款，上级部门强令登记机关及其工作人员实施前款行为的，对其直接负责的主管人员，依照前款的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百零三条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“国家有关主管部门的国家机关工作人员”“徇私舞弊”“滥用职权”“不符合法律规定条件的……申请”“公共财产、国家和人民利益遭受重大损失”“上级部门”“直接负责的主管人员”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第403条第1款（构成要件）**：国家有关主管部门的国家机关工作人员徇私舞弊、滥用职权 ∧ 对不符合条件的公司设立、登记申请或者股票、债券发行、上市申请予以批准或者登记 ∧ 致使公共财产、国家和人民利益遭受重大损失 → 构成要件成立。
- **第403条第1款有期徒刑幅度**：五年以下 = 6–60 个月。
- **第403条第2款（构成要件）**：上级部门强令登记机关及其工作人员实施第1款行为 ∧ 系直接负责的主管人员 → 对直接负责的主管人员依照前款处罚。
- **第403条第2款有期徒刑幅度**：依照前款（第1款）规定处罚 = 6–60 个月。

## 算例与边界

- 第1款三要件合取：任一要件否定 → 否定；有未定 → 未定；全部成立 → 成立。
- 第2款二要件合取：上级部门强令实施第1款行为与直接负责的主管人员均成立 → 成立；任一否定 → 否定；有未定 → 未定。
- 月数边界：5 个月否定、6 与 60 个月成立、61 个月否定。

## 待法学复核的问题

1. **“国家有关主管部门的国家机关工作人员”**：范围（证券监管、公司登记等部门）。
2. **“不符合法律规定条件的……申请”**：申请种类与条件。
3. **“徇私舞弊”“滥用职权”**：行为形式与界限。
4. **第2款“上级部门”与“直接负责的主管人员”**：范围与认定。

## 范围与验证

- 模型证明的是第403条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CompanySecuritiesApprovalAbuseCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CompanySecuritiesApprovalAbuseCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

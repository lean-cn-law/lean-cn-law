# 组织出卖人体器官罪及相关转致：刑法第234条之一

[English](../../en/topics/criminal/criminal-organ-selling.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/OrganSellingCrime.lean) · [映射分片](../../mapping/criminal/criminal-organ-selling.md)

《刑法》第234条之一规定：组织他人出卖人体器官的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。未经本人同意摘取其器官，或者摘取不满十八周岁的人的器官，或者强迫、欺骗他人捐献器官的，依照本法第二百三十四条、第二百三十二条的规定定罪处罚。违背本人生前意愿摘取其尸体器官，或者本人生前未表示同意，违反国家规定，违背其近亲属意愿摘取其尸体器官的，依照本法第三百零二条的规定定罪处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百三十四条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与既有模块不重复。
- 未纳入：“组织他人出卖人体器官”“情节严重”“未经本人同意”“强迫、欺骗”“生前意愿”“违反国家规定”“近亲属”的认定，第234条、第232条、第302条的构成要件与量刑。

## 模型核到的边界

- **第234条之一第一款**：两档法定刑（基本档、情节严重档互斥）；有期徒刑幅度 6–60、60–180 个月。
- **第234条之一第二款**：三情形择一转致第234条、第232条；年龄数值模型核“不满十八周岁”（年龄 < 18）。
- **第234条之一第三款**：两种情形转致第302条。

## 算例与边界

- 月数边界：6–60 档 5/6/60/61；60–180 档 59/60/180/181。
- 年龄边界：17 周岁成立、18 周岁否定。
- 三情形择一：任一成立 → 成立；三者全否定 → 否定；有未定且无成立 → 未定。

## 待法学复核的问题

1. **“组织他人出卖人体器官”**：行为形式。
2. **“情节严重”**：认定标准。
3. **“强迫、欺骗”与“未经本人同意”**：认定。
4. **“生前意愿”“近亲属”**：认定。

## 范围与验证

- 模型证明的是第234条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganSellingCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.OrganSellingCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。

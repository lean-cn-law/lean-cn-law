## 《刑法》第一百七十一条：出售、购买、运输假币罪与金融工作人员购买假币、以假币换取货币罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百七十一条：出售、购买伪造的货币或者明知是伪造的货币而运输，数额较大的，处三年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产。银行或者其他金融机构的工作人员购买伪造的货币或者利用职务上的便利，以伪造的货币换取货币的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处十年以上有期徒刑或者无期徒刑，并处二万元以上二十万元以下罚金或者没收财产；情节较轻的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金。伪造货币并出售或者运输伪造的货币的，依照本法第一百七十条的规定定罪从重处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金区间核验的辅助法源；第三款转致第一百七十条。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SellingBuyingTransportingCurrencyCrime` · 命名空间 `CnLaw.Semantics.CriminalCurrencyTradingTransport`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十一条第一款（构成要件） | 出售、购买伪造的货币或者明知是伪造的货币而运输（三值强 Kleene 析取：任一项成立即成立，三项均否定方为否定，其余为未定） ∧ 数额较大 → 构成要件成立；三项行为均不成立或者数额较大不成立的不成立。 | `art171_elements_iff`, `art171_elements_negated_iff`, `art171_elements_edges`, `art171_any_conduct_established_iff`, `art171_any_conduct_negated_iff` |
| 第一百七十一条第一款（三档法定刑） | 构成要件成立 ∧ 数额巨大、数额特别巨大均否定 → 基本档；构成要件成立 ∧ 数额巨大成立、数额特别巨大否定 → 数额巨大档；构成要件成立 ∧ 数额特别巨大成立 → 数额特别巨大档；三档互斥。 | `art171_penalty_tiers_iff`, `art171_penalty_tiers_negated_iff`, `art171_penalty_tiers_exclusive`, `art171_penalty_tiers_edges` |
| 第一款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art171_basic_fixed_term_bounds_iff`, `art171_basic_fixed_term_bounds_negated_iff`, `art171_basic_fixed_term_bounds_edges` |
| 第一款数额巨大档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art171_huge_fixed_term_bounds_iff`, `art171_huge_fixed_term_bounds_negated_iff`, `art171_huge_fixed_term_bounds_edges` |
| 第一款数额特别巨大档有期徒刑幅度 | 十年以上有期徒刑或者无期徒刑的有期徒刑部分为 120 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金、没收财产不在本模型。 | `art171_especially_huge_fixed_term_bounds_iff`, `art171_especially_huge_fixed_term_bounds_negated_iff`, `art171_especially_huge_fixed_term_bounds_edges` |
| 第一款基本档罚金幅度 | 二万元以上二十万元以下为 2_000_000 至 20_000_000 分（含本数）。 | `art171_basic_fine_range_iff`, `art171_basic_fine_range_negated_iff`, `art171_basic_fine_range_edges` |
| 第一款数额巨大档与数额特别巨大档罚金幅度 | 五万元以上五十万元以下为 5_000_000 至 50_000_000 分（含本数）；特别巨大档“没收财产”不在本模型。 | `art171_aggravated_fine_range_iff`, `art171_aggravated_fine_range_negated_iff`, `art171_aggravated_fine_range_edges` |
| 第一百七十一条第二款（构成要件） | 银行或者其他金融机构的工作人员 ∧ （购买伪造的货币 ∨ 利用职务上的便利以伪造的货币换取货币） → 构成要件成立；主体不符或者行为不成立的不成立。 | `art171_2_elements_iff`, `art171_2_elements_negated_iff`, `art171_2_elements_edges` |
| 第二款（三档法定刑） | 构成要件成立 ∧ 情节较轻、数额巨大或者有其他严重情节均否定 → 基本档；构成要件成立 ∧ 情节较轻成立、数额巨大或者有其他严重情节否定 → 情节较轻档；构成要件成立 ∧ 数额巨大或者有其他严重情节成立 → 加重档；三档互斥（加重优先，情节较轻次之）。 | `art171_2_penalty_tiers_iff`, `art171_2_penalty_tiers_negated_iff`, `art171_2_penalty_tiers_exclusive`, `art171_2_penalty_tiers_edges` |
| 第二款基本档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art171_2_basic_fixed_term_bounds_iff`, `art171_2_basic_fixed_term_bounds_negated_iff`, `art171_2_basic_fixed_term_bounds_edges` |
| 第二款情节较轻档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art171_2_light_fixed_term_bounds_iff`, `art171_2_light_fixed_term_bounds_negated_iff`, `art171_2_light_fixed_term_bounds_edges` |
| 第二款加重档有期徒刑幅度 | 十年以上有期徒刑或者无期徒刑的有期徒刑部分为 120 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金、没收财产不在本模型。 | `art171_2_aggravated_fixed_term_bounds_iff`, `art171_2_aggravated_fixed_term_bounds_negated_iff`, `art171_2_aggravated_fixed_term_bounds_edges` |
| 第二款基本档与加重档罚金幅度 | 二万元以上二十万元以下为 2_000_000 至 20_000_000 分（含本数）；加重档“没收财产”不在本模型。 | `art171_2_basic_or_aggravated_fine_range_iff`, `art171_2_basic_or_aggravated_fine_range_negated_iff`, `art171_2_basic_or_aggravated_fine_range_edges` |
| 第二款情节较轻档罚金幅度 | 一万元以上十万元以下为 1_000_000 至 10_000_000 分（含本数）；“并处或者单处”的具体适用不在本模型。 | `art171_2_light_fine_range_iff`, `art171_2_light_fine_range_negated_iff`, `art171_2_light_fine_range_edges` |
| 第一百七十一条第三款（转致） | 伪造货币并出售或者运输伪造的货币 → 转致成立，依照第170条的规定定罪从重处罚。 | `art171_para3_referral_iff`, `art171_para3_referral_negated_iff`, `art171_para3_referral_edges` |

**未纳入本模块。** “出售”“购买”“明知”“运输”“伪造的货币”“银行或者其他金融机构的工作人员”“利用职务上的便利”“数额较大”“数额巨大”“数额特别巨大”“其他严重情节”“情节较轻”“伪造货币”的认定（含具体数额标准），拘役、无期徒刑、没收财产、罚金的具体适用、“从重处罚”的幅度、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第171条第1款构成要件为“出售、购买伪造的货币或者明知是伪造的货币而运输（三值强 Kleene 析取） ∧ 数额较大”，三档法定刑按数额特别巨大优先于数额巨大、数额巨大优先于基本档排他划分；第2款主体为“银行或者其他金融机构的工作人员”，行为为购买伪造的货币或者利用职务上的便利以伪造的货币换取货币，三档法定刑按数额巨大或者有其他严重情节优先（有该情节者适用加重档，不再属于情节较轻）、情节较轻次之、其余为基本档划分；第3款伪造货币并出售或者运输伪造的货币的，转致第170条定罪从重处罚。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；三档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SellingBuyingTransportingCurrencyCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SellingBuyingTransportingCurrencyCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24（100%），存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第171条.md`、`第170条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-currency-trading-transport.json`](../../../data/semantic_coverage/criminal-currency-trading-transport.json)。

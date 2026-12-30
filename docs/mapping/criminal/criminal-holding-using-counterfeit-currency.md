## 《刑法》第一百七十二条：持有、使用假币罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百七十二条：明知是伪造的货币而持有、使用，数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金；数额特别巨大的，处十年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金区间核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.HoldingUsingCounterfeitCurrencyCrime` · 命名空间 `CnLaw.Semantics.CriminalHoldingUsingCounterfeitCurrency`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十二条（构成要件） | 明知是伪造的货币而持有、使用（三值强 Kleene 析取：任一项成立即成立，两项均否定方为否定，其余为未定） ∧ 数额较大 → 构成要件成立；两项行为均不成立或者数额较大不成立的不成立。 | `art172_elements_iff`, `art172_elements_negated_iff`, `art172_elements_edges`, `art172_any_conduct_established_iff`, `art172_any_conduct_negated_iff` |
| 第一百七十二条（三档法定刑） | 构成要件成立 ∧ 数额巨大、数额特别巨大均否定 → 基本档；构成要件成立 ∧ 数额巨大成立、数额特别巨大否定 → 数额巨大档；构成要件成立 ∧ 数额特别巨大成立 → 数额特别巨大档；三档互斥。 | `art172_penalty_tiers_iff`, `art172_penalty_tiers_negated_iff`, `art172_penalty_tiers_exclusive`, `art172_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art172_basic_fixed_term_bounds_iff`, `art172_basic_fixed_term_bounds_negated_iff`, `art172_basic_fixed_term_bounds_edges` |
| 数额巨大档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art172_huge_fixed_term_bounds_iff`, `art172_huge_fixed_term_bounds_negated_iff`, `art172_huge_fixed_term_bounds_edges` |
| 数额特别巨大档有期徒刑幅度 | 十年以上有期徒刑为 120 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；本档不设无期徒刑；罚金、没收财产不在本模型。 | `art172_especially_huge_fixed_term_bounds_iff`, `art172_especially_huge_fixed_term_bounds_negated_iff`, `art172_especially_huge_fixed_term_bounds_edges` |
| 基本档罚金幅度 | 一万元以上十万元以下为 1_000_000 至 10_000_000 分（含本数）；“并处或者单处”的具体适用不在本模型。 | `art172_basic_fine_range_iff`, `art172_basic_fine_range_negated_iff`, `art172_basic_fine_range_edges` |
| 数额巨大档罚金幅度 | 二万元以上二十万元以下为 2_000_000 至 20_000_000 分（含本数）。 | `art172_huge_fine_range_iff`, `art172_huge_fine_range_negated_iff`, `art172_huge_fine_range_edges` |
| 数额特别巨大档罚金幅度 | 五万元以上五十万元以下为 5_000_000 至 50_000_000 分（含本数）；该档“没收财产”不在本模型。 | `art172_especially_huge_fine_range_iff`, `art172_especially_huge_fine_range_negated_iff`, `art172_especially_huge_fine_range_edges` |

**未纳入本模块。** “明知”“伪造的货币”“持有”“使用”“数额较大”“数额巨大”“数额特别巨大”的认定（含具体数额标准），拘役、没收财产、罚金的具体适用、“并处或者单处”的裁量、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第172条构成要件为“明知是伪造的货币而持有 ∨ 使用（三值强 Kleene 析取） ∧ 数额较大”；三档法定刑按数额特别巨大优先于数额巨大、数额巨大优先于基本档排他划分；有期徒刑月数依第45条与第99条核定（6–36、36–120、120–180），数额特别巨大档为“十年以上有期徒刑”而不含无期徒刑；三档罚金依次为一万元以上十万元以下、二万元以上二十万元以下、五万元以上五十万元以下。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；三档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HoldingUsingCounterfeitCurrencyCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HoldingUsingCounterfeitCurrencyCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24（100%），存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第172条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-holding-using-counterfeit-currency.json`](../../../data/semantic_coverage/criminal-holding-using-counterfeit-currency.json)。

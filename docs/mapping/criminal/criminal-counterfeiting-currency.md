## 《刑法》第一百七十条：伪造货币罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百七十条：伪造货币的，处三年以上十年以下有期徒刑，并处罚金；有下列情形之一的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产：（一）伪造货币集团的首要分子；（二）伪造货币数额特别巨大的；（三）有其他特别严重情节的。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CounterfeitingCurrencyCrime` · 命名空间 `CnLaw.Semantics.CriminalCounterfeitingCurrency`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十条（构成要件） | 伪造货币 → 构成要件成立；未伪造货币的不成立。 | `art170_elements_iff`, `art170_elements_negated_iff`, `art170_elements_edges` |
| 第一百七十条（三项特别情形） | （一）伪造货币集团的首要分子、（二）伪造货币数额特别巨大、（三）有其他特别严重情节，任一成立即特别情形成立（三值强 Kleene 析取）；三项均不成立的不成立；任一项未定且其余不成立时为未定。 | `art170_aggravating_circumstances_iff`, `art170_aggravating_circumstances_negated_iff`, `art170_aggravating_circumstances_edges` |
| 第一百七十条（两档法定刑） | 构成要件成立 ∧ 三项特别情形均否定 → 基本档（三年以上十年以下有期徒刑，并处罚金）；构成要件成立 ∧ 三项特别情形之一成立 → 加重档（十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产）；两档互斥。 | `art170_penalty_tiers_iff`, `art170_penalty_tiers_negated_iff`, `art170_penalty_tiers_exclusive`, `art170_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art170_basic_fixed_term_bounds_iff`, `art170_basic_fixed_term_bounds_negated_iff`, `art170_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | “十年以上有期徒刑或者无期徒刑”的有期徒刑部分为 120 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金、没收财产不在本模型。 | `art170_aggravated_fixed_term_bounds_iff`, `art170_aggravated_fixed_term_bounds_negated_iff`, `art170_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “伪造”“货币”“伪造货币集团的首要分子”“数额特别巨大”“其他特别严重情节”的认定（含具体数额标准），无期徒刑、罚金、没收财产的具体适用（第170条“并处罚金”未规定罚金数额幅度），自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第170条构成要件为“伪造货币”；三项特别情形按三值强 Kleene 析取，任一成立即进入加重档，三项均否定为基本档；有期徒刑月数依第45条与第99条核定（36–120、120–180），加重档“十年以上有期徒刑或者无期徒刑”在本模型中只核有期徒刑部分，不含无期徒刑。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；两档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CounterfeitingCurrencyCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CounterfeitingCurrencyCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24（100%），存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第170条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-counterfeiting-currency.json`](../../../data/semantic_coverage/criminal-counterfeiting-currency.json)。

## 《刑法》第三百三十九条：非法处置进口的固体废物罪、擅自进口固体废物罪与走私废物转致

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百三十九条：违反国家规定，将境外的固体废物进境倾倒、堆放、处置的，处五年以下有期徒刑或者拘役，并处罚金；造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康的，处五年以上十年以下有期徒刑，并处罚金；后果特别严重的，处十年以上有期徒刑，并处罚金。未经国务院有关主管部门许可，擅自进口固体废物用作原料，造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康的，处五年以下有期徒刑或者拘役，并处罚金；后果特别严重的，处五年以上十年以下有期徒刑，并处罚金。以原料利用为名，进口不能用作原料的固体废物、液态废物和气态废物的，依照本法第一百五十二条第二款、第三款的规定定罪处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SolidWasteImportsCrime` · 命名空间 `CnLaw.Semantics.CriminalSolidWasteImports`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第339条第一款（构成要件） | 违反国家规定 ∧ 将境外的固体废物进境 ∧ 倾倒、堆放、处置 → 构成要件成立。 | `art339_para1_elements_iff`, `art339_para1_elements_negated_iff`, `art339_para1_elements_edges` |
| 第339条第一款基本档 | 构成要件成立 ∧ 未造成重大环境污染事故 ∧ 未达后果特别严重 → 五年以下有期徒刑或者拘役，并处罚金。 | `art339_para1_basic_tier_iff`, `art339_para1_basic_tier_negated_iff`, `art339_para1_basic_tier_edges` |
| 第339条第一款重大环境污染事故档 | 构成要件成立 ∧ 造成重大环境污染事故 ∧ 未达后果特别严重 → 五年以上十年以下有期徒刑，并处罚金；三档互斥。 | `art339_para1_accident_tier_iff`, `art339_para1_accident_tier_negated_iff`, `art339_para1_accident_tier_edges` |
| 第339条第一款后果特别严重档 | 构成要件成立 ∧ 后果特别严重 → 十年以上有期徒刑，并处罚金。 | `art339_para1_especially_serious_tier_iff`, `art339_para1_especially_serious_tier_negated_iff`, `art339_para1_especially_serious_tier_edges` |
| 第339条第一款有期徒刑幅度 | 基本档 6–60 个月；事故档 60–120 个月；特别严重档 120–180 个月（第45条十五年上限）。 | `art339Para1BasicFixedTermBounds_iff`, `art339Para1AccidentFixedTermBounds_iff`, `art339Para1EspeciallySeriousFixedTermBounds_iff`, 及各 `*_negated_iff`/`*_edges` |
| 第339条第二款（构成要件） | 未经国务院有关主管部门许可 ∧ 擅自进口固体废物用作原料 ∧ 造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康 → 构成要件成立。 | `art339_para2_elements_iff`, `art339_para2_elements_negated_iff`, `art339_para2_elements_edges` |
| 第339条第二款基本档 | 构成要件成立 ∧ 未达后果特别严重 → 五年以下有期徒刑或者拘役，并处罚金。 | `art339_para2_basic_tier_iff`, `art339_para2_basic_tier_negated_iff`, `art339_para2_basic_tier_edges` |
| 第339条第二款后果特别严重档 | 构成要件成立 ∧ 后果特别严重 → 五年以上十年以下有期徒刑，并处罚金；两档互斥。 | `art339_para2_especially_serious_tier_iff`, `art339_para2_especially_serious_tier_negated_iff`, `art339_para2_especially_serious_tier_edges` |
| 第339条第二款有期徒刑幅度 | 基本档 6–60 个月；特别严重档 60–120 个月。 | `art339Para2BasicFixedTermBounds_iff`, `art339Para2EspeciallySeriousFixedTermBounds_iff`, 及各 `*_negated_iff`/`*_edges` |
| 第339条第三款（转致） | 以原料利用为名 ∧ 进口不能用作原料的固体废物、液态废物和气态废物 → 依照第152条第二款、第三款的规定定罪处罚。 | `art339_para3_referral_iff`, `art339_para3_referral_negated_iff`, `art339_para3_referral_edges` |

**未纳入本模块。** “违反国家规定”“境外的固体废物”“倾倒、堆放、处置”“重大环境污染事故”“公私财产遭受重大损失或者严重危害人体健康”“后果特别严重”“国务院有关主管部门许可”“不能用作原料的固体废物、液态废物和气态废物”的认定，拘役、罚金，第152条第二款、第三款的构成要件与量刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第339条第一款构成要件为三要件合取，按事故与后果分三档（基本档、事故档、特别严重档，互斥）；第二款构成要件为三要件合取，分两档（基本档、特别严重档，互斥）；第三款为二要件合取转致第152条；有期徒刑月数依第45条与第99条核定（6–60、60–120、120–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SolidWasteImportsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.SolidWasteImportsCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第339条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-solid-waste-imports.json`](../../../data/semantic_coverage/criminal-solid-waste-imports.json)。

## 《刑法》第三百四十条：非法捕捞水产品罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百四十条：违反保护水产资源法规，在禁渔区、禁渔期或者使用禁用的工具、方法捕捞水产品，情节严重的，处三年以下有期徒刑、拘役、管制或者罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AquaticResourceFishingCrime` · 命名空间 `CnLaw.Semantics.CriminalAquaticResourceFishing`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第340条（构成要件） | 违反保护水产资源法规 ∧ （在禁渔区 ∨ 禁渔期 ∨ 使用禁用的工具、方法捕捞水产品） ∧ 情节严重 → 构成要件成立。 | `art340_elements_iff`, `art340_elements_negated_iff`, `art340_elements_edges` |
| 第340条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。 | `art340_fixed_term_bounds_iff`, `art340_fixed_term_bounds_negated_iff`, `art340_fixed_term_bounds_edges` |

**未纳入本模块。** “保护水产资源法规”“禁渔区”“禁渔期”“禁用的工具、方法”“水产品”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，以及拘役、管制与罚金的具体适用，均由外部规范或事实核定。

月数输入只适用于已知拟判月数的第340条有期徒刑。第45条但书涉及的第50条死缓减刑、第69条数罪并罚不进入本项核验。月数未查明时也不应填入 0。例如，已知拟判 5 个月或 37 个月，核验结果为超出范围。

**适用说明。** 第340条构成要件为“违反保护水产资源法规 ∧ （禁渔区 ∨ 禁渔期 ∨ 禁用工具、方法） ∧ 情节严重”；法定刑为三年以下有期徒刑、拘役、管制或者罚金；有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AquaticResourceFishingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（见对应提交的 CI）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AquaticResourceFishingCrime.lean --check-downstream`（生成 31 个候选，本地按默认上限选取 24 个，全部有效且均被拦截）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第340条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-aquatic-resource-fishing.json`](../../../data/semantic_coverage/criminal-aquatic-resource-fishing.json)。

## 《企业破产法》第六十六条：对法院裁定的复议申请

《中华人民共和国企业破产法》（cn_03_020，2006-08-27 通过，2007-06-01 施行）第六十六条：债权人对人民法院依照本法第六十五条第一款作出的裁定不服的，债权额占无财产担保债权总额二分之一以上的债权人对人民法院依照本法第六十五条第二款作出的裁定不服的，可以自裁定宣布之日或者收到通知之日起十五日内向该人民法院申请复议。复议期间不停止裁定的执行。

模型以齐分（fen）精确刻画比例：无财产担保债权总额 > 0 且 2×所代表无担保债权额 ≥ 总额；以申请天数 ≤ 15 刻画十五日期限。

模块 `CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration`，命名空间 `CnLaw.Semantics.Bankruptcy.RulingReconsideration`。与既有 `Bankruptcy` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第66条（复议申请） | 符合主体条件的债权人对第65条相关裁定不服 ∧ 申请天数 ≤ 15 ∧ 2×代表额 ≥ 总额（总额>0） ∧ 复议期间不停止裁定执行 → 第66条要求成立。 | `art66_ruling_reconsideration_iff`, `art66_ruling_reconsideration_negated_iff`, `art66_ruling_reconsideration_edges` |

**未纳入本模块。** 主体资格（一般债权人对第65条第1款裁定／占无财产担保债权总额二分之一以上债权人对第65条第2款裁定）、十五日期限与复议不停止执行的具体认定，均由外部规范或事实核定。

**适用说明。** 第66条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration.lean --check-downstream`（生成 20 个候选；拦截 20/20，存活 0 个（无效变异 2 个））。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/enterprise_bankruptcy_law.md` 第六十六条；全国覆盖登记见 [`data/semantic_coverage/bankruptcy-ruling-reconsideration.json`](../../../data/semantic_coverage/bankruptcy-ruling-reconsideration.json)。

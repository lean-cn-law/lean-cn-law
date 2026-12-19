---

## 资源税计征、免减征门控与定义阈值

《中华人民共和国资源税法》 · cn_05_056 · 2019-08-26 通过 · 2020-09-01 施行 · 核对 2026-12-17

模块 `CnLaw.Semantics.Economic.Taxation.ResourceTaxRelief` · 命名空间 `CnLaw.Semantics.ResourceTaxRelief`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 3.1、3.3 | 从价按销售额、从量按销售数量乘以具体适用税率。模型以精确分子计税额，依据或税率为零时税额为零，且对依据与税率分别单调不减。 | `assessment_zero`, `assessment_mono_base`, `assessment_mono_rate` |
| 4 | 未分别核算或不能准确提供时从高适用税率。税率以规范化有理数输入，同计征方式且同适用单位时取高者；跨方式或跨单位无单价结构不能比较，模型显式记为未定，不虚构换算；负税率或空单位标识一律不予比较。 | `higherRate_same`, `higherRate_cross`, `higherRate_invalid` |
| 5 | 自用应税产品纳税，自用于连续生产应税产品的不缴纳。 | `selfUse_iff`, `continuous_production_exempt` |
| 6.1、6.2 | 免征两项；减征四项，比例依次为百分之二十、三十、四十、三十，单独核算时应纳比例依次为 80、70、60、70。 | `reductionPercent_mem`, `payable_exempt`, `payable_reduction`, `payable_reduction_values` |
| 8 | 免减税项目未单独核算或不能准确提供的，不予免税或者减税，应纳比例回到 100；单独核算状态未定且主张优惠时不推定享受；免征状态未定且单独核算未被否定时结果未定，不把未定当作不成立。无优惠主张时恒为 100；减征资格待核定且免征未成立、单独核算未被否定时结果未定，不坍缩为无减征。 | `payable_not_accounted`, `payable_undetermined_accounting`, `payable_no_relief`, `payable_reduction_undetermined` |
| 16.1.1 | 低丰度四类阈值均为严格低于，恰等于阈值不属于低丰度，低一单位属于；丰度以有理数计，全称充要刻画。 | `lowAbundance_boundary`, `lowAbundance_iff` |
| 16.1.2、16.1.4–1.6 | 高含硫三十克以上含本数，含量以有理数计；深水超过三百米不含本数，水深以有理数米计，三百点五米属于深水；稠油粘度或密度任一达到下限含本数，均以有理数计；高凝油高于四十摄氏度不含本数，凝固点以有理数摄氏度计，四十点一度属于高凝油。 | `highSulfur_boundary`, `highSulfur_iff`, `deepwater_boundary`, `deepwater_iff`, `heavyOil_boundary`, `heavyOil_iff`, `highPourPoint_boundary`, `highPourPoint_iff` |
| 16.1.7 | 衰竭期矿山须设计年限超过十五年（年限与储量以有理数计，十五点五年亦可），且剩余储量降至原设计百分之二十以下（含本数，交叉相乘精确比较）或剩余年限不超过五年（含本数）。 | `depletedMine_design_years_boundary`, `depletedMine_reserve_boundary`, `depletedMine_iff` |

所引原文逐字核对仓库固定镜像逐条规范层。税目税率表具体税率、省级幅度税率与计征方式选择、国务院及省级另行免减征（第6条第3款、第7条）作为外部参数或另核事项，不在本专题确定。免征与减征同时主张的优先顺序本法未明示，模型取免征优先，待法学复核；多项减征叠加本法未明示，配套规范《财政部 税务总局关于资源税有关问题执行口径的公告》（财政部 税务总局公告2020年第34号）第9条规定不得叠加、择一执行，其第6条另定同税目不同税率从高，模型只取单项减征。跨计征方式「从高」的实务口径暂按待补解释空白线索登记；跨方式税率高低无全序与第16条粘度单位量纲问题已有既有发现证明，本专题不重证。独立原文对照与法学复核均待开展，未主张立法缺陷。

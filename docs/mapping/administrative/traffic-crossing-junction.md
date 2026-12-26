## 非机动车靠右、横过道路与交叉路口规则

本批次在借道首发试点之上补齐道路交通安全法第 57 条第 1 款无非机动车道靠右行驶分支与三值逻辑共享接口，并完成 2021 年道路交通安全法第 38、44、47 条及 2017 年实施条例第 38、51、52、68、69、70(1) 条的横过道路与交叉路口形式化建模。七个语义模块均保持纯内核证明与法源绑定，无全局生成物或语料改动。[借道与靠右](../../../CnLaw/Semantics/Administrative/RoadTraffic/Borrowing.lean) · [横过机动车道](../../../CnLaw/Semantics/Administrative/RoadTraffic/Crossing.lean) · [跨条引用](../../../CnLaw/Semantics/Administrative/RoadTraffic/JunctionReferences.lean) · [机动车路口](../../../CnLaw/Semantics/Administrative/RoadTraffic/Junction.lean) · [信号灯路口](../../../CnLaw/Semantics/Administrative/RoadTraffic/Signal.lean) · [非机动车路口](../../../CnLaw/Semantics/Administrative/RoadTraffic/NonMotorJunction.lean) · [成对路口交互](../../../CnLaw/Semantics/Administrative/RoadTraffic/JunctionPairs.lean)

模型逐条独立评估各项通行义务、许可与禁止，对未知事实保留待定，对现场交警指挥与未明示优先关系显式返回审查状态。跨条援引模块基于锁定语料摘要与已解析引用精确锚定条例第 52 条援引第 51 条第(二)(三)项及第 69 条援引第 68 条第(一)(二)(三)项，并排除未援引项。成对交互模块支持统一与分来向不对称管制，证明无控路口直行机动车与右方转弯非机动车同时触发条例第 52 条第(二)项与第 69→68 条第(一)项时严格先后无解，并将[国法秘政函〔2008〕393号](https://gaj.sh.gov.cn/shga/wzXxfbZfgkxx/detail?pa=7e6fb2fa2038e3832b066686f677d800574a4a073de20cc22104f4bb83dec2765d2890feca604032)对机非混合组合的适用性保留为显式开关，不作立法缺陷主张。[道交法原文](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html) · [实施条例原文](https://xzfg.moj.gov.cn/front/law/detail?LawID=75)

全国目录补充登记道交法第 38、44、47 条（第 57 条已于借道首发试点登记）；实施条例各条未在全国法律目录中单列。复现命令为 `python -m unittest discover -s scripts/tests -p test_traffic_crossing_junction.py` 与 `lake build CnLaw.Semantics.Administrative.RoadTraffic.JunctionPairs`。

## 道路交通安全法登记定理

| 法条 | 核验问题 | 命名空间 | 定理 |
| --- | --- | --- | --- |
| 38 | 交警正在指挥时的通行依据 | `CnLaw.Semantics.RoadTrafficJunction` | `officer_selects_direction` |
| 44 | 无信号、标线和指挥时的停车瞭望 | `CnLaw.Semantics.RoadTrafficJunction` | `article44_uncontrolled_also_requires_stop_look` |
| 47 | 人行横道与路口控制义务并存的例子 | `CnLaw.Semantics.RoadTrafficJunctionPairs` | `controlled_crosswalk_preserves_independent_duties` |

---

## 《中华人民共和国可再生能源法》第 2、32 条：法定术语定义与跨法术语相对性

[《中华人民共和国可再生能源法》](https://flk.npc.gov.cn/)（`cn_07_014`，2010-04-01 施行，核对日期 2026-12-15）。
跨法对照引用《中华人民共和国能源法》（`cn_07_024`，2025-01-01 施行）第 75 条第 1 款定义表述，依全国骨架镜像逐字核对，仅作术语作用域辅助法源。
本案对应法学复核认领 [#447](https://github.com/lean-cn-law/lean-cn-law/issues/447) 与线索 `1ef4fe27aa1a`、`6491e489ccce`。第 32 条引文逐字核对国家法律法规数据库官方现行文本，包括引言“本法中下列用语的含义：”及（一）至（四）项，四项定义分别绑定引文与模型。
模块 `CnLaw.Semantics.Ecology.RenewableEnergy.TermDefinitions`，命名空间 `CnLaw.Semantics.RenewableEnergy.Terms`。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第 2 条第 1 款 | 可再生能源按六类列明来源及“等非化石能源”界定；在《可再生能源法》第 2 条的同一适用域内，并列“仅限本法文义”与“参照《能源法》第 75 条第 1 款短周期自然补充再生表述”两项候选。合成要素上两法外延并非处处一致。 | `renewableLawDefinition_iff`、`renewable_cross_law_not_equivalent`、`renewable_candidates_pending`、`renewable_scope_readings_disagree` |
| 第 2 条第 2 款 | 水力发电适用本法由国务院能源主管部门规定并报国务院批准；非水力发电不由本款特别处理。 | `hydroSpecialChain_iff`、`hydroSpecialChain_tri_iff` |
| 第 2 条第 3 款 | 通过低效率炉灶直接燃烧利用秸秆、薪柴、粪便等，即使满足生物质能定义亦不适用本法。 | `appliesToBiomass_iff`、`appliesToBiomass_tri_iff` |
| 第 32 条 | 第（一）项：生物质能定义为利用自然界的植物、粪便以及城乡有机废物转化成的能源；在《可再生能源法》第 32 条的同一适用域内，并列“仅限本法文义”与“参照《能源法》第 75 条第 1 款植物和城乡有机废物经生物、化学或物理过程转化”两项候选。该法定义在模型中落入本法定义但不反向；就粪便原料与过程要件存在外延差异。第（二）项：独立电力系统按不与电网连接、单独运行、可再生能源电力系统三要件定义；第（三）项：能源作物按专门种植、提供能源原料、草本或木本定义；第（四）项：生物液体燃料按利用生物质资源生产及甲醇、乙醇、生物柴油等液体燃料定义。 | `biomassLawDefinition_iff`、`biomass_energyLaw_implies_law`、`biomass_cross_law_not_equivalent`、`biomass_candidates_pending`、`biomass_scope_readings_disagree`、`independentSystem_iff`、`energyCrop_iff`、`bioLiquid_iff` |
| 《能源法》第 75 条第 1 款（对照，不属第 32 条） | 可再生能源按六类列明来源或短周期自然补充再生界定；生物质能按利用植物和城乡有机废物经生物、化学或物理过程转化成的能源界定；该定理仅刻画《能源法》定义，不归入《可再生能源法》第 32 条覆盖。 | `energyLawRenewableDefinition_iff`、`energyLawBiomassDefinition_iff` |

合成回归使用抽象要素：在六类之外、属于非化石能源但不具备短周期自然补充再生属性的合成要素上，两法可再生能源定义给出相反结果；在仅来自粪便、不具有植物或城乡有机废物标记且未经过生物、化学或物理过程转化、已转化为能源的合成要素上，两法生物质能定义亦给出相反结果。此外《能源法》生物质能定义成立必使本法定义成立，反方向不成立。样本仅用于检验定义结构差异，不对任何现实能源品种作归属判断。

依据法律术语相对性，两法同名术语分列各自作用域，不强行合并为统一类型或全局谓词；“粪便”是否落入“城乡有机废物”以及具体转化工艺认定保留为外部事实。两项术语的跨法候选解释均以本法目标条文为共同适用域，仅对照“仅限本法文义”与“跨法参照”两种读法，均标为 `unverified`，不进入现行规则集。本模块只证明定义文义结构及同一适用域内的识别差异，不认定 `legislativeDefect`、`interpretiveGap` 或 `constructiveLeave`。请复核跨法适用时各法定义的作用域边界、是否存在转致条款及《能源法》定义的解释口径。尚未进行独立 Norm 对照与法学复核定性。

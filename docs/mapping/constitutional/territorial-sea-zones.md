
## 领海及毗连区海域划分、主权范围与管制门控

《中华人民共和国领海及毗连区法》 · cn_02_022 · 1992-02-25 通过、公布，依第17条自公布之日起施行 · 核对 2026-12-17

模块 `CnLaw.Semantics.Constitutional.TerritorialSea.ZonesAndControl` · 命名空间 `CnLaw.Semantics.Constitutional.TerritorialSea.ZonesAndControl`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 2 第3款 | 领海基线向陆地一侧的水域为内水；向陆一侧与水域两要件同时成立才成立，陆地（非水域）不因在基线向陆一侧而成为内水，无被否定而有未定时未定。 | `internalWaters_iff`, `internalWaters_negated_of_land`, `internalWaters_undetermined_propagates` |
| 3 | 领海宽度从基线量起为十二海里，外部界限为距基线最近点等于十二海里的线；基线向海一侧距离（海里，有理数）不超过十二为领海，距离为负不给出分类，界限两侧分数值（十一点五、十二、十二点五海里）逐项核定，非负距离必属三类海域之一，距离更近者不越出领海。 | `zoneOfDistance_none_iff`, `zoneOfDistance_territorial_iff`, `zoneOfDistance_boundaries`, `zoneOfDistance_partition`, `zoneOfDistance_territorial_monotone` |
| 4 | 毗连区为领海以外邻接领海的一带海域，宽度十二海里，外部界限距基线最近点等于二十四海里；距离超过十二而不超过二十四为毗连区，超过二十四在毗连区以外，二十四减十二等于十二与毗连区宽度一致。 | `zoneOfDistance_contiguous_iff`, `zoneOfDistance_beyond_iff`, `zoneOfDistance_contiguous_width` |
| 5 | 对领海的主权及于领海上空、领海的海床及底土，三者同时成立；不在领海时本条不给出结论、三者均未定，不推出空域、海床或底土无主权（点位可能在内水或陆地领土）；是否在领海未定时同样未定。 | `sovereigntyScope_established_iff`, `sovereigntyScope_undetermined_propagates` |
| 7 | 外国潜水艇和其他潜水器通过领海必须在海面航行并展示其旗帜；义务适用而未海面航行或者未展示旗帜即违反，两者同时履行则不违反本条，未定传播。 | `submarineDuty_iff`, `submarineBreach_iff`, `submarineBreach_negated_of_compliant`, `submarineBreach_undetermined_propagates` |
| 11 | 国际组织、外国的组织或者个人在领海内进行科学研究、海洋作业等活动须经批准；该等主体已进入进行此类活动而未经批准者由有关机关依法处理，主体不属于前款范围、未进入或已批准任一确定反证即不触发本款处理；主体、进入或批准未定且其他要件无已知反证时处理地位才未定，不把未定当作未经批准，未定不能覆盖确定反证。 | `researchApprovalDuty_iff`, `researchHandling_iff`, `researchHandling_negated_iff`, `researchHandling_undetermined_iff`, `researchHandling_not_entered`, `researchHandling_undetermined_propagates` |
| 12 | 外国航空器只有根据协定、协议，或者经批准或者接受，方可进入领海上空；两条路径任一成立即满足本条条件，两者均被否定才不满足，有未定而无成立时未定。 | `aircraftEntryPermitted_iff`, `aircraftEntryPermitted_negated_iff`, `aircraftEntryPermitted_undetermined_propagates` |
| 13 | 中华人民共和国有权在毗连区内，为防止和惩处在其陆地领土、内水或者领海内违反安全、海关、财政、卫生或者入境出境管理法律、法规的行为行使管制权；行使地点在毗连区（距离超过十二海里而不超过二十四海里）只是界限条件，不能只凭海里数判定，次参所含地域与五类限定须同时成立（如十八海里处次参明确被否定则管制被否定、次参待核则管制待核），任一要件被否定即被否定，无确定反证且至少一项未定才未定，距离不超过十二海里时不在毗连区、本条管制不触发。 | `controlCategories_count`, `contiguousControl_iff`, `contiguousControl_negated_iff`, `contiguousControl_undetermined_iff`, `contiguousControl_undetermined_propagates`, `contiguousControl_of_distance`, `contiguousControl_distance_examples`, `contiguousControl_not_in_territorial` |

所引原文逐字核对仓库固定镜像逐条规范层。第6、8、10条外国船舶通过与第14条紧追已有既有专题登记，本专题不重证。距离与各事实认定为外部核定输入；基线本身与界限线计入内侧海域的口径、独立原文对照与法学复核均待开展，未主张立法缺陷。

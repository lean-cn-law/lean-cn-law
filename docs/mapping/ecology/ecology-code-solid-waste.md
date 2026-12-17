# 《中华人民共和国生态环境法典》固体废物污染防治专章

[《中华人民共和国生态环境法典》](https://ecro.mee.gov.cn/fgbz/fl/202604/t20260416_1148993.html)（`cn_07_001`）自 2026-08-15 起施行。本专题逐字核验仓内 `OFFICIAL_EXCERPTS.md`（`lexifina/china-law@8cfb75c`）所载固体废物污染防治分编第464、465、466、468、475、480、481条原文，并以第486条作为第464条适用范围界定的体系依据。

模块 `CnLaw.Semantics.Ecology.EcologicalCode.SolidWaste`，命名空间 `CnLaw.Semantics.Ecology.EcologicalCode.SolidWaste`。

| 条款 | 规则和证明范围 | 公开定理 |
|---|---|---|
| 第464条 | 固体废物污染防治与液态废物污染防治适用本分编；污染海洋的固体废物、放射性固体废物、排入水体的废水及其他污染事项不适用。以第486条两款作为体系依据。 | `chapterScope_spec` |
| 第465条 | 生产、生活和其他活动中产生，丧失原有利用价值或被抛弃、放弃，并具备固态、半固态或置于容器中气态形态的物品、物质，或者法律、行政法规规定纳入固体废物管理的物品、物质，属于固体废物。三要件无害化加工路径或者鉴别标准与程序认定路径任一成立时除外。 | `solidWaste_established_iff`、`solidWaste_harmless_route`、`solidWaste_identified_not_waste`、`solidWaste_statutory_inclusion`、`solidWaste_unverified_exclusion` |
| 第466条 | 描述减量化、资源化、无害化原则与明示六环节全过程管控的覆盖：全部落实为 established；明确有一项未落实为 negated；只有事实未核定时为 undetermined。这里的 negated 只表示原则或环节的覆盖不完整，不是本条违法成立，也不直接对应罚则。不以「等」外发明新环节，也不否定「等」的概括外延。 | `principleAndProcess_iff`、`principleAndProcess_missing_stage`、`principleAndProcess_unknown_stage` |
| 第468条第2至4款 | 贮存须同时具备临时性与置于特定设施或场所两项要素。利用包括直接作为替代原材料或燃料使用，或从固体废物中提取物质作为原材料或燃料。处置包括焚烧或其他改变理化生物特性的方法并达到减量、减容、减害效果之一，或者最终置于符合生态环境保护规定要求的填埋场。 | `storage_iff`、`utilization_iff`、`disposal_established_iff`、`disposal_landfill_route` |
| 第475条 | 产生、收集、贮存、运输、利用、处置六环节的单位和其他生产经营者均属义务主体；防治措施与擅自处置禁止分别判断，经授权或未查明是否擅自时不当然构成本条擅自处置违反。 | `pollutionPrevention_scope_iff`、`pollutionPrevention_measure_iff`、`pollutionPrevention_violation_iff`、`pollutionPrevention_authorized_exception` |
| 第480条 | 仅收集、贮存、运输、利用、处置五环节的单位和其他生产经营者触发本条设施、设备和场所管理维护义务；三类对象管理维护与正常运行使用须全部成立。该条未列举「产生」活动。 | `facilityMaintenance_scope_iff`、`facilityMaintenance_performance_iff`、`facilityMaintenance_generation_only` |
| 第481条 | 生态保护红线区域、永久基本农田集中区域及其他经核定需要特别保护的区域，禁止建设工业固体废物、建筑垃圾、危险废物集中贮存、利用、处置的设施、场所和生活垃圾填埋场。一般区域或明列范围外其他设施不触发本条禁止。 | `constructionBan_iff`、`constructionBan_otherArea`、`constructionBan_generalArea`、`constructionBan_otherFacility` |

**共同口径**　事实状态沿用 `FactStatus` 三值逻辑，未查明保留 `undetermined`，不当作否定，也不将否定当作相对许可。模型只核各条所列积极条件、定义或禁止要件，不判断行政许可、处罚幅度、民事责任、规划环评或跨条竞合。

**适用边界**　第464条以事项类别区分分编适用，不判断具体活动是否已构成污染；第465条为法典总则性定义，本模块不把它限缩为分编专属定义；第466条仅描述原则与六环节的覆盖状态：明确未落实为 negated，只表示覆盖不完整，不是本条违法成立，也不直接对应罚则；事实未核定时才为 undetermined；第468条第1款责任与第480条「产生」环节未纳入本模块正面规则，第475条与第480条主体范围的差异已由定理显性保留。

**待法学复核**

- 第464条结合第486条对海洋固体废物、放射性固体废物、液态废物和排入水体废水的类别边界，以及类别是否存在交叉情形。
- 第465条「以及法律、行政法规规定纳入固体废物管理的物品、物质」是否作为独立列入路径；抛弃、放弃与价值丧失的三值组合；强制性国家产品质量标准、公众健康和生态安全等开放概念的外部认定。
- 第466条「产生、收集、贮存、运输、利用、处置等」中「等」是否保留明示六环节以外事项，以及三项原则与全过程管控的规范强度。
- 第468条「焚烧和用其他改变……」是否按择一方法路径解释，减量、减容、减害是否按择一效果解释，以及最终填埋与焚烧路径的独立关系。
- 第475条防扬散、防流失、防渗漏与其他措施是否可按并列择一处理，具体废物种类与场所是否要求逐项采取；「擅自」是否作为六类处置行为的共同前置要件，以及经授权行为的其他规范评价。
- 第480条未列举「产生」活动是否确为立法有意限定，以及「设施、设备和场所」三类对象与「正常运行和使用」的规范关系。
- 第481条「其他需要特别保护的区域」的核定依据、「集中贮存、利用、处置」的设施属性识别，以及从本条不禁止中不得推出当然允许。

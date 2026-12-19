## 放射性污染防治分编里哪些行为被禁止，哪些界线仍待核定？

[《中华人民共和国生态环境法典》](https://ecro.mee.gov.cn/fgbz/fl/202604/t20260416_1148993.html)（`cn_07_001`）自 2026-08-15 施行。本专题核对第 600–643 条放射性污染防治分编中八组可判定义务与禁令，条文逐字取自仓库锚点 `lexifina/china-law@8cfb75cfc5` 的逐条正文，并与全国骨架 `CnLawNational/S/Ecology/S001`、`CnLawNational/N/Ecology/S001` 的条款结构及款次核对。第 1242 条已废止《放射性污染防治法》，本专题仅以现行法典为法源，不将旧单行法作为现行规则。模型范围不含第 600–605、607–609、611–617、619–622、624、626–638、640–641 条，也不含第 606 条第 2 款、第 623 条第 2 款；以上未建模不等于无义务。

模块及命名空间 `CnLaw.Semantics.Ecology.EcologicalCode.RadioactivePollution`。事实、标准符合性、名录、许可与违法评价均以“已证实、已否定、未核定”三值输入；未查明保持未定，不推定成立，也不推定违法。模型未设定任何数值阈值。

| 条款 | 事实与判断 | 定理 |
| --- | --- | --- |
| 606.1 | 含有放射性物质的产品或射线装置不符合国家放射性污染防治标准的，不得出厂、销售；出厂或销售任一成立即触发禁止。符合标准、不属于产品与射线装置范围，或符合性尚未核定时，分别不触发或保持未定。 | `product_prohibition_iff`, `conforming_product_not_prohibited`, `unknown_standard_open`, `out_of_scope_not_prohibited` |
| 610 | 第一句要求放射性标识与中文警示说明同时具备，任一欠缺即未满足；第二句覆盖五类场所及运输放射性物质的工具，未设明显放射性标志即未满足。仅运输射线装置的工具未被第二句明列；标识与警示均未核定时保持未定。 | `label_omission_iff`, `site_omission_iff`, `ray_device_transport_not_site_scope`, `unknown_label_open` |
| 618.1 | 禁止在规划限制区内建设可能威胁核设施安全的易燃、易爆、腐蚀性物品生产、贮存设施以及人口密集场所。“可能威胁核设施安全的”是否同时限定人口密集场所存在两种句法读法：宽读法下人口密集场所独立禁止，窄读法下两类对象均须具备威胁要件。设施类别任一项成立均纳入；威胁要件未核定时窄读法保持未定。两种读法均未取得有权解释确认，仅并列对照，不主张立法瑕疵。 | `goods_facility_iff`, `zone_broad_iff`, `zone_narrow_iff`, `zone_readings_diverge`, `zone_threat_unknown_open` |
| 623.1 | 单位和其他生产经营者从事放射性同位素或射线装置生产、销售、使用，须取得许可证；未取证而从事任一活动即触发无证禁止。网络销售禁止独立以在线销售放射性同位素或射线装置为要件，不以持证或主体身份为前提；在线销售的并非该类对象时不触发。许可证未核定时保持未定。 | `unlicensed_operation_iff`, `online_sale_iff`, `online_sale_independent_of_license_and_subject`, `unknown_license_open`, `non_sale_online_not_prohibited` |
| 625 | 单独存放、禁止与易燃、易爆、腐蚀性物品等一起存放、贮存场所防火防盗防射线泄漏并指定专人保管、贮存领取使用归还时登记检查并账物相符，四项分别核对。三项具体列举或“等”所指其他同类物品任一项成立均触发同放禁止；未核定的“等”物品范围由外部认定，不将列举封闭。 | `co_storage_violation_iff`, `separation_violation_iff`, `safeguards_violation_iff`, `records_violation_iff`, `other_similar_item_covered` |
| 639 | 低、中水平放射性固体废物应按国家规定实行近地表或中等深度处置；高水平实行集中的深地质处置；两类路径分别核对，水平类别未核定时保持未定。禁止在内河水域和海上处置放射性固体废物，该禁止不因废物水平类别而限缩。 | `low_mid_disposal_iff`, `high_level_disposal_iff`, `water_disposal_violation_iff`, `unknown_level_open`, `water_disposal_prohibited_all_levels` |
| 642 | 专门从事放射性废物贮存、处理、处置的单位须经审查批准并取得许可证；仅贮存、处理本单位产生的放射性废物的，无需取得许可证，但例外不含处置。应取证而未取证、或不按许可证要求从事活动，构成第 2 款禁止。第 3 款按文义：将放射性废物提供或委托给无许可证的单位和个人贮存、处理、处置即触发禁止，不将第 1 款本单位废物例外直接移作第 3 款排除条件；另将“无许可证”排除依法无需取证者的体系读法列为未定性候选（status 为 `unverified`），两种读法结果不一致或一为确定一为未定时保持未定。 | `exemption_blocked_by_disposal`, `own_waste_storage_treatment_exempt`, `license_omission_iff`, `operation_violation_iff`, `operation_unknown_not_presumed`, `entrustment_violation_iff`, `licensed_recipient_permitted`, `entrustment_reading_conflict_undetermined`, `entrustment_unknown_exemption_open` |
| 643 | 禁止的是“违反法律规定”的输入或经境内转移，而非一切输入与过境转移；放射性废物与被放射性污染的物品均为对象。法律评价为不违反规定时，即使对象与行为事实成立也不触发禁止；违反规定要件未核定时保持未定。 | `transboundary_prohibition_iff`, `lawful_import_or_transit_not_prohibited`, `unknown_lawfulness_open`, `no_transfer_no_prohibition` |

**适用边界与外部核定**　国家放射性污染防治标准、建筑材料放射性核素控制标准、放射性废物水平分类与清洁解控、规划限制区范围与国务院管理办法、国务院放射防护许可规定、射线装置与放射性物质的具体识别、许可证书载明条件、处置是否符合国家规定、“等”所指同类物品、进出口或转移是否违反法律规定等，均须由有权机关文件及个案事实另行核定。第 642 条的批准机关为国务院生态环境主管部门，本模型只将“已经批准并取得许可证”作为外部事实，不补造审查程序。第 606 条第 2 款、第 623 条第 2 款与第 642 条“具体办法由国务院制定”的授权内容均未形式化。

**冲突与解释留白**　使用 FactStatus 允许同时输入相互矛盾的事实：例如同一废物同时被认定为低、中水平与高水平，或同时存在单独存放与同放事实，模型会让两条义务或多项违反同时成立，须回到事实复查，不以收窄输入域掩盖矛盾。第 618 条威胁要件的修饰范围是待法学复核的解释分歧，不作为已证成缺陷。第 642 条第 3 款主模型按文义采“无许可证即触发禁止”，不将第 1 款本单位废物例外直接作为排除条件；受托方接收他人提供或委托的废物时，并非仅贮存、处理本单位产生的废物，例外不能当然适用。将依法无需取证者排除出“无许可证”的体系读法仅作为未定性候选（status 为 `unverified`）并列呈现，两种读法冲突时保持未定，不认定为立法缺陷；第 2 款“专门从事”与第 1 款例外的体系解释仍作为复核点。第 643 条的“违反法律规定”保留为独立要件，未建模成绝对禁止。

**验证状态**　已通过模块单文件 Lean 类型检查（`lake env lean`）。语义架构门禁、覆盖脚本与其他全仓流水线以仓库实际运行结果为准；本专题未进行独立法学复核，也不声称 CI 已通过。

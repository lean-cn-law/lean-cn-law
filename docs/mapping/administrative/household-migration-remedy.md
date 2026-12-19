---

## 《中华人民共和国户口登记条例》第 10、11、13 条：迁移证件与迁入登记

[《中华人民共和国户口登记条例》](https://flk.npc.gov.cn/)（`cn_04_001`，1958-01-09 施行，核对日期 2026-12-15）。
本案对应法学复核认领 [#444](https://github.com/lean-cn-law/lean-cn-law/issues/444) 与线索 `e422be1afdcd`。第 13 条第 2 款三项分项逐字核对国家法律法规数据库官方现行文本，并按全国骨架 `S001` 1958 年“一、二、三”分段存储格式对应为“（一）至（三）”编号。另据公安部公通字〔2021〕12号第47条，遗失或过期可向签发公安机关申请补领、换领，并凭所得迁移证件申请登记。
模块 `CnLaw.Semantics.Administrative.HouseholdRegistration.MigrationCertificate`，命名空间 `CnLaw.Semantics.HouseholdRegistration`。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第 10 条 | 迁出前申报迁出登记、领取迁移证件并注销户口；农村迁往城市须持录用、录取或准予迁入证明之一；迁往边防地区须经常住地县、市、市辖区公安机关批准。 | `moveOutChain_iff`、`ruralToUrbanRequirement_iff`、`borderRequirement_iff` |
| 第 11 条 | 被征集服现役的公民持入伍通知书申报迁出登记并注销户口，本条不发迁移证件。 | `militaryMoveOut_iff` |
| 第 13 条第 1 款 | 到达迁入地后城市三日内、农村十日内申报迁入；当前持有效迁移证件者（由原证曾获发且未遗失、毁损或过期，或已取得补发、换发有效迁移证件导出）应缴销证件；缺少日期保留未定。 | `migrationWindow_iff`、`migrationWindow_boundary`、`migrationWindow_unknown`、`currentMigrationCertificate_iff`、`surrenderChain_iff` |
| 第 13 条第 2 款 | 无迁移证件者仅列举复员转业退伍军人、回国华侨留学生、被释放人员三类凭证基础。模型区分原证是否曾获发、遗失、毁损或过期、申请补领、已获有效迁移证与仅持其他替代材料，并从状态导出当前持证：补领取得有效迁移证件后，当前持证与补领路径成立，而条例文义路径不成立，两条路径不再混同，未缴销时缴销义务触发；从未获发迁移证件或原证毁损、过期且无列举证件时，当前持证与条例文义路径均为否定，不产生缴销要求；原证遗失且未取得有效证件、仅持其他替代材料时，严格文义下无本条例内申报凭证基础，无证替代申报读法与之并列且均为未核验候选。补领与无证替代申报不同，毁损情形另核。 | `documentRouteLiteral_iff`、`documentRouteViaReissue_iff`、`documentRouteWithSubstitute_iff`、`missingDocument_blocks_literal`、`literal_text_no_route`、`reissue_obtained_consistent`、`invalid_original_certificate_no_route`、`substitute_readings_disagree`、`readingCandidates_pending` |

合成回归：到达日第 50 日时，城市第 53 日仍在三日内、第 54 日逾期；农村第 60 日仍在十日内、第 61 日逾期；到达日缺失或申报日为任意自然日缺失时均保留未定。从未获发迁移证件或原证毁损、过期且无列举证件的合成样本中，当前持证与条例文义路径均为否定，亦不产生缴销要求。遗失原证且未获有效迁移证、仅持其他替代材料的合成样本中，当前持证、严格文义路径与补领路径均为否定，无证替代申报读法得出可申报，二者在一致输入上结论相反；补领取得有效迁移证件样本中，当前持证与补领路径成立而条例文义路径否定，未缴销时缴销合规链为否定（应履行缴销）。

“三日内/十日内”以到达日与申报日的自然日序号差刻画，具体期间起算、节假日顺延及本人或户主身份须另核。本模块只证明条例明文条件、补领取得新证后的持证与缴销衔接及候选解释差异；公通字〔2021〕12号第47条的补领、换领途径与无证替代申报不同，异地受理、原机关无法联系、毁损情形及各地实际办理另核，不进入现行规则集，不认定 `legislativeDefect`、`interpretiveGap` 或 `constructiveLeave`。尚未进行独立 Norm 对照与法学复核定性。

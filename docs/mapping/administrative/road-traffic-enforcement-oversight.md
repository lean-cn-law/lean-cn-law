## 缴库、层级监督与执法程序的适用边界

模块 `CnLaw.Semantics.Administrative.RoadTraffic.EnforcementOversight`，命名空间 `CnLaw.Semantics.Administrative.RoadTraffic.EnforcementOversight`。

[《中华人民共和国道路交通安全法》](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html)（`cn_04_044`），2021-04-29 施行的第三次修正文本。

| 条款 | 适用条件、效果与对照 | 定理 |
| --- | --- | --- |
| 82(1) | 交管部门收缴的罚款及依法没收的违法所得逐笔核对。应缴额为正时，少一分仍有缺口，足额则无缺口，多记一分待核。缺任一金额或应缴为零也待核。 | `traffic_treasury_shortfall`, `traffic_treasury_missing`, `traffic_treasury_cent` |
| 84(3) | 上级交管部门应监督下级交管部门的执法活动。已经监督时，义务成立而未履行的判断为否。 | `traffic_supervision_duty` |
| 85(2) | 确认机关及线索类别后，收到检举或控告且事项属其职责，才触发及时查处义务。已收件但明确无职责，否定该项义务。职责待查则待核。 | `traffic_complaint_remit` |
| 87(2) | 主体已确认时，违法、轻微、未影响通行三项须齐备。违法待核但明确不轻微，可排除这条放行路径。 | `traffic_release_route` |

既有 EnforcementSafeguards 在职责（第85条）或违法（第87条）未获确认时保留待核。补充模型将其分别作为必要条件，任一必要条件明确为否即可排除组合。这两种处理范围待法学复核。主体未确认仍不作判断。

金额以分计，异常账目转核。未判断罚缴分离例外、移送义务、指控是否属实或具体处罚。

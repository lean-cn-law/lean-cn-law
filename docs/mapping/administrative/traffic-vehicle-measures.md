## 何时扣车、退车或强制报废

模块 `CnLaw.Semantics.Administrative.RoadTraffic.VehicleMeasures`，命名空间 `CnLaw.Semantics.RoadTraffic.VehicleMeasures`。

[《中华人民共和国道路交通安全法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_79dc72ea621f4a9b8adec327abf5d0e1.html)（`cn_04_044`）第三次修正于 2021-04-29 [公布并施行](https://www.mod.gov.cn/gfbw/qwfb/yw_214049/4884331_5.html)。所引分句与固定镜像 `lexifina/china-law@8cfb75cf/法律/道路交通安全法` 一致。2026-12-19 检索未见 2026-08-28 后通过的新版本。

| 条款 | 公安机关交通管理部门的措施与边界 | 证明 |
| --- | --- | --- |
| 92(3) | 公路客运或货运机动车有前两款任一违法行为，违法状态尚未消除时应扣车。行为已明而消除与否未知，继续扣留依据待核。 | `load_hold_until_clearance` |
| 95(1) | 上路时未悬挂号牌、未放置检验合格标志或保险标志、未随车携带行驶证或驾驶证，任一情形成立，触发扣车和通知义务。实际依本款扣车后，提供相应牌证、标志或补办手续即应及时退车。 | `papers_hold_and_notice`、`traffic_papers_return` |
| 96(4) | 依本条扣车后，提供相应合法证明或补办手续即可触发及时退车义务。若两条均涉及，已提供第95条材料、未补办且合法证明待核，第96条的退还依据仍待核。 | `traffic_lawful_proof_return`、`traffic_return_distinct_evidence` |
| 97 | 分别查警报器和标志灯具是否安装及安装是否合法。仅前者非法时，强制拆除并收缴的对象仅为前者。 | `traffic_device_independence` |
| 98(1) | 所有人或管理人未按规定投保交强险，扣车至按规定投保后。两种身份均未获肯定时，模型保留未决。 | `traffic_insurance_role_pending`、`traffic_insurance_hold_ends` |
| 100(1)、100(3) | 驾驶拼装车或已达报废标准的机动车上路，应收缴并强制报废。出售已达报废标准的车即使没有上路也有同一处置依据。拼装本身不足以触发出售分支。 | `traffic_road_scrap_grounds`、`traffic_sale_scrap_grounds`、`traffic_sale_without_road_use` |

按同一机动车、同一事由分别判断。第 92 条前两款行为由外部按款核实，不计算罚款档次。第 95 条按发现时的悬挂、放置和随车携带要求核查。第 95、96 条的实际扣车和其后补正分别取证，第 96 条只查退还。第 98 条区分最初未投保和后续投保。

事实矛盾时由录入者将争议事实标为待核。任一充分条件得到确认即可成立，任一必要条件被否定则该依据不成立。第 98 条另设身份待核处理。单项依据不成立不能推出免责或整车可以放行。模型不判断多项措施的执行先后、实际履行、及时性的具体时限或罚款，未据此认定法律缺陷或竞争解释。

## 《海上交通安全法》第七十四条：遇险应变与弃船义务

[《中华人民共和国海上交通安全法》第七十四条](https://yjgl.sz.gov.cn/zwgk/xxgkml/qt/ztzl/yjzt/csaqfxzhjcyjtxjs/fgzcwj/content/post_10205196.html)（`cn_04_005`，2021-04-29 修订，2021-09-01 施行）。

模块 `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties` · 命名空间 `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第一款 | 所有人、经营人或管理人采取有效措施。 | `art74_owner_prevent_loss_iff`, `art74_owner_prevent_loss_negated_iff`, `art74_owner_prevent_loss_edges` |
| 第二款配合义务 | 船舶遇险且为该船乘客。 | `art74_passenger_duty_iff`, `art74_passenger_duty_negated_iff`, `art74_passenger_duty_edges` |
| 第二款配合履行 | 义务适用且服从指挥、配合采取相关应急措施。 | `art74_passenger_cooperation_iff`, `art74_passenger_cooperation_negated_iff`, `art74_passenger_cooperation_edges` |
| 第二款知情权 | 遇险、乘客身份及信息必要性。服从、配合、实际获知均不影响权利。 | `art74_passenger_right_iff`, `art74_passenger_right_negated_iff`, `art74_passenger_right_edges`, `art74_right_independent` |
| 第二款尚未获知 | 享有权利且尚未获知这项信息。 | `art74_necessary_information_missing_iff`, `art74_necessary_information_missing_negated_iff`, `art74_necessary_information_missing_edges` |
| 第三款 | 船长决定弃船并落实三项要求。 | `art74_captain_abandon_ship_iff`, `art74_captain_abandon_ship_negated_iff`, `art74_captain_abandon_ship_edges` |

船舶遇险时，该船乘客应服从船长指挥，配合采取相关应急措施。先查义务是否适用，再查这两项行为。

对某项险情信息，查明船舶遇险、乘客身份和信息必要性，就能判断该乘客是否有权获知。是否服从、是否配合、是否已经获知均不影响这项权利。权利成立而乘客尚未获知时，另行标记这一事实。责任人、过错和赔偿留待另查。

第一款只查遇险船舶或海上设施的所有人、经营人或管理人是否已采取有效措施防止、减少生命财产损失和海洋环境污染。船舶、海上设施自身的履行不在本项范围。第三款核对船长决定弃船后，是否组织乘客、船员依次离船，尽力抢救法定航行资料并最后离船。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_005/articles/第074条.md`；全国覆盖登记见 [`data/semantic_coverage/maritime-distress-response.json`](../../../data/semantic_coverage/maritime-distress-response.json)。

## 机动车申请登记时免检，登记后还要定期检验吗？

模块 `CnLaw.Semantics.Administrative.VehicleRegistration.Roadworthiness`，命名空间 `CnLaw.Semantics.Administrative.VehicleRegistration.Roadworthiness`。

[《中华人民共和国道路交通安全法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_79dc72ea621f4a9b8adec327abf5d0e1.html)（`cn_04_044`）于2021-04-29第三次修正，[修改决定](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/ggjgs/art/2023/art_655fd17913dd49aab919b09fbca2c795.html)自公布之日起施行。2026-12-19核对，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/道路交通安全法` 一致。

免检只针对申请登记时的检验。该车登记后上路，仍须按规定定期检验。下表按同一机动车所处阶段分别核对。

| 条款 | 条件、效果与边界 | 定理 |
| --- | --- | --- |
| 8(1) | 未登记且需要临时上路时应取得临时通行牌证。已经取证时，义务成立，缺证状态为否。 | `temporary_permit_trigger`、`temporary_permit_missing` |
| 9(2) | 公安机关交通管理部门自受理申请起应在5个工作日内完成登记审查。“内”含本数，计入4、5日均合限，6日超期，日数未知则待核。 | `registration_review_window`、`registration_review_unknown` |
| 10(1) | 申请登记时原则上须检验。生产企业经国家机动车产品主管部门依国家安全技术标准认定、属该车型新车、出厂检验达标、已取得检验合格证，四项齐备才免检。前三项成立时，缺证须检，证书情况未知则待核。 | `registration_exemption_iff`、`registration_inspection_required` |
| 11(2) | 号牌须按规定悬挂并保持清晰、完整。即使悬挂合规，号牌破损致不完整仍不合要求。不能据此推断故意。 | `motor_plate_compliance` |
| 13(1) | 已登记且平时上道路行驶的机动车，即使申请登记时免检，仍须定期检验。在此范围内，提供行驶证和机动车第三者责任强制保险单，检验机构应予检验。用平板车送检或送检方式不明，两项义务均成立。仅保险单是否提供待核时，定期检验义务仍成立，机构义务的材料条件待核。 | `periodic_vehicle_scope`、`inspection_station_trigger`、`exempt_new_car_later_inspection` |
| 14(3) | 达到报废标准即禁行，实际上路才出现本句所禁行为。即使登记尚在、号牌合规，禁行仍成立。 | `retirement_road_use`、`registered_vehicle_still_barred` |

只核表列分句。第9条以已受理并完成审查为前提，起算规则和工作日历由外部核定，不计算发证时间。第13条在首句范围内理解第二句，材料未齐不能据此推断可以拒检或附加条件。检验周期和报废标准另核。

各项事实分成立、否定和未核定。必要条件中一项明确为否即可否定该组合，其余条件均成立而一项待核则保留未定。模型不判断全部上路条件、处罚或个案责任。

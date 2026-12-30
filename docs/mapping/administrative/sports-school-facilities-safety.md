---

## 学校体育场地、保险机制与运动伤害风险防控

[体育法](https://www.sport.gov.cn/n10503/c24405484/content.html)第 32、33 条按 2022 年 6 月 24 日修订、[2023 年 1 月 1 日施行](https://www.12371.cn/2022/06/24/ARTI1656076255262887.shtml)的文本核对。见[器材管理案例](../../topics/administrative/sports-school-facilities-safety.md)。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Sports.SchoolSafety`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第32条第1款 | 学校体育场地、设施和器材都须按国家有关标准配置。任一类别确认不符即有配置缺口。 | `provision_gap_iff` |
| 第32条第1款 | 学校须定期检查并维护。配置合标也可能存在检查或维护缺口。 | `upkeep_gap_iff`、`compliant_setup_only` |
| 第32条第1款 | 已经到达适宜更新的时点而未适时更新才形成更新缺口。时机不明且尚未更新时保留待核。 | `renewal_gap_iff`、`renewal_boundary` |
| 第32条第2款 | 学校体育场地须保障体育活动需要。未保障、随意占用、挪作他用均可单独形成所查缺口。 | `use_gap_iff`、`use_gap_excluded` |
| 第32条第2款 | 满足体育活动需要不能抵销已查明的用途问题。未查明有无挪用且其他条件正常，结论仍待核。 | `use_is_independent` |
| 第33条第1款 | 国家负责建立健全学生体育活动意外伤害保险机制。已建立仍须核实是否健全。 | `mechanism_gap_iff` |
| 第33条第2款 | 逐一核实教育行政部门和学校对学校体育活动的安全管理、运动伤害风险防控。任一职责确未落实均有缺口。 | `prevention_gap_iff`、`prevention_gap_excluded` |
| 第33条第2款 | 国家保险机制健全不能代替学校或教育行政部门的工作。另核实主体及活动范围。 | `insurance_not_prevention`、`actor_and_activity_limits` |
| 第32条第1款 | 核准场地配置、用途、保险机制和学校体育安全管理的版本及款次。 | `school_sport_sources` |

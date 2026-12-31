---

## 母婴保健的属地管理和服务职责

依[母婴保健法](https://wsjk.ln.gov.cn/wsjk/zfxxgk/fdzdgknr/lzyj/fl/2025102214523931942/index.shtml)及[修正决定](https://kjs.mof.gov.cn/gongzuodongtai/201711/t20171106_2744313.htm)，分开核对政府措施、部门管理、机构专项职责和服务缺口。[实施办法](https://www.jiangyin.gov.cn/doc/2025/06/25/1369741.shtml)第34、44条供核对边界。

模块和定理前缀为 `CnLaw.Semantics.Social.MaternalInfantHealth.RegionalResponsibilities`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第28条 | 各级人民政府均须采取措施加强母婴保健、提高医疗保健服务水平，促进事业发展。 | `general_gap_iff`、`general_gap_excluded` |
| 第28条 | 对由环境因素所致、严重危害母亲和婴儿健康的地方性高发性疾病，另查积极防治措施。 | `prevention_gap_iff`、`prevention_gap_excluded`、`measures_and_prevention_differ` |
| 第29条 | 县级以上地方人民政府卫生行政部门管理本行政区域内的母婴保健工作。 | `administration_iff`、`administration_excluded` |
| 第29条 | 地方卫生行政部门的层级限制与各级政府采取措施的范围不同，行政区域也须核实。 | `levels_and_borders` |
| 第30条 | 省级人民政府卫生行政部门指定的医疗保健机构在本行政区域内承担专项职责。 | `special_duty_iff`、`special_duty_excluded` |
| 第30条 | 监测和技术指导均须承担，仅完成监测仍可能存在履职缺口。 | `technical_gap_iff`、`technical_gap_excluded`、`monitoring_alone_insufficient` |
| 第31条 | 医疗保健机构依国务院卫生行政部门规定承担职责范围内的工作，建立工作规范、提高医学技术水平、采取便民措施并做好服务。 | `service_gap_iff`、`service_gap_excluded` |
| 第31条 | 未获省级指定的医疗保健机构仍可能欠缺职责范围内的便民措施。 | `service_without_designation` |
| 第28条 | 核对第28至31条四处引文的法律、版别、条号及款次。 | `responsibility_sources` |

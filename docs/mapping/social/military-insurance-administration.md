## 军人保险的经办职责与个人权益记录

对照[军人保险法](https://www.nhsa.gov.cn/art/2012/4/27/art_104_6421.html)与[公布文本](https://jjjcz.mee.gov.cn/djfg/gjflfg/fl/201204/t20120401_444444.html)，按第38、39条区分军队后勤（联勤）机关财务部门和地方社会保险经办机构，以下分别简称军队财务部门和地方经办机构。缺口仅针对本行职责。

模块和定理前缀为 `CnLaw.Semantics.Social.MilitaryInsurance.Administration`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第38条第1款 | 军队财务部门和地方经办机构各自负有建立健全军人保险经办管理制度的义务。 | `system_gap_iff`、`system_gap_excluded` |
| 第38条第2款 | 军队财务部门对到期应付的军人保险金须按时足额支付。 | `payment_gap_iff`、`payment_gap_excluded` |
| 第38条第2款 | 迟付和少付各自构成缺口。尚未到期与足额情况待核分别判断。 | `late_or_short` |
| 第38条第3款 | 军队财务部门和地方经办机构应及时办理各自负责的军人保险和社会保险关系转移接续手续。 | `transfer_gap_iff`、`transfer_gap_excluded` |
| 第38条第3款 | 地方经办机构可能缺少健全的制度或延误职责内的接续手续，第2款的支付职责另有主体。 | `local_agency_can_miss_transfer` |
| 第39条第1款 | 分别核对军人身份和随军未就业的军人配偶身份。第2款沿用相同对象范围。 | `covered_person_iff`、`covered_person_excluded` |
| 第39条第1款 | 配偶路径同时要求随军和未就业，军人本人不受这两项限制。 | `spouse_needs_both_conditions` |
| 第39条第1款 | 军队财务部门应建档并及时、完整、准确记录个人缴费、国家补助、待遇享受等个人权益。 | `entry_gap_iff`、`entry_gap_excluded` |
| 第39条第1款 | 军队财务部门还须定期将个人权益记录单送达本人。 | `delivery_gap_iff`、`delivery_gap_excluded` |
| 第39条第1款 | 建档和记录均无缺口仍可能未向本人按期送达。漏记补助与准确性待核有别。 | `accurate_file_and_missing_statement` |
| 第39条第2款 | 军队财务部门和地方经办机构均应向所列对象提供军人保险和社会保险咨询等相关服务。 | `advice_gap_iff`、`advice_gap_excluded` |
| 第39条第2款 | 地方经办机构未提供应提供的咨询可能有缺口，第1款的记录单送达义务由军队财务部门承担。 | `local_advice_without_delivery_duty` |
| 第38条第1款 | 核实第38、39条五款引文的法律、版别、条号及款次。 | `administration_sources` |

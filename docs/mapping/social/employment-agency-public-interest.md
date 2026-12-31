---

## 公益性就业服务与职业中介活动

依[就业促进法](https://www.gjxfj.gov.cn/2015-04/24/c_139960051.htm)及[修正决定](https://www.samr.gov.cn/djzcj/zcfg/fl/art/2023/art_b1691ebb86de439abaaeae675d4947d7.html)分条核对。[人力资源市场暂行条例](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d0f9fd2e7dcb4286a55c87b188f38bbc.html)仅供比较。补贴和捐助为正向判断，其余分别检查禁令和履职缺口。

模块和定理前缀为 `CnLaw.Semantics.Social.EmploymentPromotion.AgencyServices`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第36条第1款 | 县级以上地方人民政府对职业中介机构提供的公益性就业服务按规定给予补贴。 | `subsidy_duty_iff`、`subsidy_duty_excluded` |
| 第36条第2款 | 国家鼓励社会各界为公益性就业服务捐赠或资助，不要求受支持者一定是职业中介机构。 | `encouraged_support_iff`、`encouraged_support_excluded`、`aid_without_agency` |
| 第37条第1款 | 地方各级人民政府和有关部门不得独自或与他人联合举办经营性的职业中介机构。 | `founding_breach_iff`、`founding_breach_excluded` |
| 第37条第1款 | 按规定补贴公益服务不能豁免联合举办经营性职业中介机构的禁令。 | `subsidy_no_exception_for_joint_founder` |
| 第37条第2款 | 地方各级人民政府和有关部门、公共就业服务机构举办的招聘会不得向劳动者收费。 | `fair_fee_breach_iff`、`fair_fee_breach_excluded` |
| 第37条第2款 | 公共就业服务机构属于招聘会收费禁令的举办者范围，第一款另查政府或部门身份。 | `different_organizers` |
| 第38条 | 县级以上人民政府和有关部门应加强管理、鼓励提高中介服务质量，发挥职业中介机构促进就业的作用。 | `oversight_gap_iff`、`oversight_gap_excluded` |
| 第38条 | 管理职责有县级以上限制，县级以下地方政府仍受举办禁令约束。 | `below_county_still_bound_by_ban` |
| 第39条第1款 | 从事职业中介活动应遵循合法、诚实信用、公平、公开原则。 | `principle_gap_iff`、`principle_gap_excluded` |
| 第39条第2款 | 用人单位通过职业中介机构招用人员，应向该机构如实提供岗位需求信息。 | `vacancy_gap_iff`、`vacancy_gap_excluded` |
| 第39条第3款 | 禁止任何组织或个人利用职业中介活动侵害劳动者合法权益。 | `rights_breach_iff`、`rights_breach_excluded` |
| 第39条第2款 | 未提供岗位需求信息和利用中介活动侵害劳动者权益须分开查证。 | `disclosure_and_harm_differ` |
| 第36条 | 锁定第36至39条八段引文的法律、版别、条号与款次。 | `agency_service_sources` |

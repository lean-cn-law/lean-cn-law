## 退役军人就业创业中的支持措施、服务义务与待遇条件

依据[退役军人保障法](https://dva.hlj.gov.cn/dva/c111632/202412/c00_31794448.shtml)分别核对第38至41条的政策、职责和个人条件。待遇适用边界参见[退役军人安置条例](https://www.mee.gov.cn/zcwj/gwywj/202408/t20240802_1083259.shtml)第85条。

模块和定理前缀为 `CnLaw.Semantics.Social.VeteransProtection.EmploymentSupport`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第38条 | 就退役军人就业创业整体核对政府推动、市场引导、社会支持和鼓励、扶持。 | `policy_mix_iff`、`policy_mix_excluded` |
| 第39条第1款 | 各级人民政府对退役军人就业创业的指导或服务有一项未加强，构成本款所核缺口。 | `government_gap_iff`、`government_gap_excluded` |
| 第39条第2款 | 县级以上地方退役军人工作主管部门须加强宣传、组织、协调，会同有关部门以专场招聘会等形式开展就业推荐和职业指导。 | `department_gap_iff`、`department_gap_excluded` |
| 第39条第2款 | 其他适当形式可替代专场招聘会，会同有关部门与职业指导仍须核对。 | `other_form_without_fair` |
| 第39条第2款 | 第2款有县级门槛，第1款的政府职责适用于各级。 | `levels_not_interchangeable` |
| 第40条 | 残疾退役军人具备法定评残路径之一，且有劳动能力和就业意愿，优先享受国家规定的残疾人就业优惠政策。 | `policy_priority_iff`、`policy_priority_excluded` |
| 第40条 | 退役后补评残疾等级仍须核实劳动能力和就业意愿。 | `supplemental_rating_still_needs_intent` |
| 第41条第1款 | 公共人力资源服务机构未提供应提供的职业介绍、创业指导等服务，或向退役军人收费，均有缺口。 | `free_gap_iff`、`free_gap_excluded` |
| 第41条第2款 | 国家鼓励经营性人力资源服务机构和社会组织提供免费或者优惠服务。 | `encouraged_offer_iff`、`encouraged_offer_excluded` |
| 第41条第2款 | 优惠收费可落入第2款鼓励范围，但不能满足第1款的免费要求。 | `discount_is_not_free` |
| 第41条第3款 | 退役军人未能及时就业，在人力资源和社会保障部门办理求职登记后，还须符合相关规定才能依本款享受失业保险待遇。 | `insurance_route_iff`、`insurance_route_excluded` |
| 第41条第3款 | 仅凭求职登记不能认定待遇条件已满足，其他条件待核与不满足分开。 | `registration_alone_insufficient` |
| 第38条 | 核对第38至41条七处引文的法律、版别、条号与款次。 | `employment_measure_sources` |

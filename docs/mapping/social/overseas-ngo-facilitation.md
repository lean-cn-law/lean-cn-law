---

## 境外非政府组织依法活动的便利措施

按[境外非政府组织境内活动管理法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_9b8ae77c383e4756b8e221995d85d375.html)第四章和[修正施行依据](https://ngo.mps.gov.cn/ngo/portal/view.do?p_articleId=270012)核对。支持范围、指引工作、政策权利和办理资格为正向判断，缺口与收费违反禁令另列。

模块和定理前缀为 `CnLaw.Semantics.Social.OverseasNGO.Facilitation`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第33条 | 国家保障和支持境外非政府组织在中国境内依法开展的活动。 | `support_scope_iff`、`support_scope_excluded` |
| 第33条 | 各级人民政府有关部门应当就上述活动提供必要的便利和服务。 | `service_gap_iff`、`service_gap_excluded` |
| 第34条 | 国务院公安部门和省级人民政府公安机关会同有关部门制定活动领域和项目目录，公布业务主管单位名录，为开展活动提供指引。 | `guidance_work_iff`、`guidance_work_excluded` |
| 第35条第1款 | 县级以上人民政府有关部门应依法提供政策咨询、活动指导服务。 | `advice_gap_iff`、`advice_gap_excluded` |
| 第33条、第35条第1款 | 必要便利和服务适用于各级有关部门，政策咨询和活动指导有县级以上的限制。 | `service_levels_differ` |
| 第35条第2款 | 登记管理机关应通过统一网站公布设立代表机构的申请程序和临时活动备案程序，供境外非政府组织查询。 | `publication_gap_iff`、`publication_gap_excluded` |
| 第34条、第35条第2款 | 目录和名录齐全，临时活动备案程序仍可能未公布。 | `directory_does_not_replace_procedures` |
| 第36条 | 代表机构依法享受税收优惠等政策。逐项核实政策条件。 | `policy_right_iff`、`policy_right_excluded` |
| 第37条 | 对境外非政府组织代表机构进行年度检查不得收费。 | `fee_breach_iff`、`fee_breach_excluded` |
| 第36、37条 | 不满足某项税收优惠条件，仍适用年检不得收费的规定。 | `no_tax_condition_for_fee_ban` |
| 第38条 | 代表机构首席代表和代表中的境外人员，可以凭登记证书、代表证明文件等依法办理就业等工作手续。 | `work_access_iff`、`work_access_excluded`、`overseas_status_for_both_roles` |
| 第33至38条 | 八处引文对应的版别、条号和款次。 | `facilitation_sources` |

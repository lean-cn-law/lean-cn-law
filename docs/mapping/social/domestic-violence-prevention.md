## 家庭暴力预防中的分工与履职边界

按[反家庭暴力法](https://www.pwccw.gd.gov.cn/gjzc/content/post_15416.html)第8至12条及[公布文本](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=91377)核对。缺口排除可能源于不适用，也可能源于所查工作已做。第9条只判断范围。第10条“依法”的外部条件参照[人民调解法](https://fgw.sh.gov.cn/cmsres/c3/c3d26c28a1a4456aa630407a399d228f/44f5b53b0e4533eeb4642b834d9c750c.pdf)第3、17条。

模块和定理前缀为 `CnLaw.Semantics.Social.DomesticViolence.Prevention`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第8条 | 乡镇人民政府、街道办事处的组织工作有无缺口，按辖区和期间分别核查。 | `organizing_gap_iff`、`organizing_gap_excluded` |
| 第8条 | 对相关工作，居民委员会、村民委员会、社会工作服务机构分别负配合协助职责。组织工作已做，协助仍可能缺失或待核。 | `assistance_gap_iff`、`assistance_gap_excluded`、`organized_but_assistance_open` |
| 第8条 | 组织与协助均定位到第8条。 | `local_sources` |
| 第9条 | 各级政府支持的对象和服务均有开放列举。核实其他社会组织和其他相应服务，不能据此直接请求拨款。 | `support_scope_iff`、`support_scope_excluded`、`both_lists_remain_open` |
| 第9条 | 核对支持职责的法源版本和位置。 | `service_source` |
| 第10条 | 对人民调解组织，明确拒绝排除本项未调解缺口。无人明确拒绝仍需核实自愿等其他条件。 | `mediation_gap_iff`、`mediation_gap_excluded`、`refusal_and_missing_consent` |
| 第10条 | 核对依法调解的法源版本和位置。 | `mediation_source` |
| 第11条 | 用人单位须已发现本单位人员有家庭暴力情况。只查明已作批评教育，不能排除调解、化解工作有缺口。 | `employer_gap_iff`、`employer_gap_excluded`、`criticism_alone_and_discovery` |
| 第11条 | 核对发现后单位职责的法源版本和位置。 | `employer_source` |
| 第12条 | 未成年人的监护人须以文明方式开展家庭教育，依法履行监护和教育职责。逐项判断有无缺口。 | `care_gap_iff`、`care_gap_excluded` |
| 第12条 | 另核监护人是否实施家庭暴力。教育方式不文明不能直接证明违反禁令。 | `ban_iff`、`ban_excluded`、`care_does_not_decide_violence` |
| 第12条 | 监护人的积极职责与禁令均定位到第12条。 | `guardian_sources` |

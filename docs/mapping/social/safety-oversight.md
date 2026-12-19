## 安全生产举报如何办理，事故责任何时查明？

模块 `CnLaw.Semantics.Social.SafetyOversight.ReportsAndInquiry`，命名空间 `CnLaw.Semantics.SafetyOversight.ReportsAndInquiry`。

[《中华人民共和国安全生产法》](https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml)（`cn_06_016`）采用[2021-06-10 修正、自 2021-09-01 施行的文本](https://www.jyg.gov.cn/yjj/zwxxgk/zc/zcfg/art/2025/art_82287695941c47e8979e05325f794859.html)。[2026-11-06 修改决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)自公布之日起施行，仅改本法第8条第1款，与所引条款无关。2026-12-19 核对应急管理部正文，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/安全生产法` 一致。

下表按条.款定位。每次只核同一事项。监管部门指负有安全生产监督管理职责的部门。未核定或证据有冲突的事实填未定。指定主体不符或不明时，对该主体的判断待核。否定仅说明所查条件不成立，不能推出免责。

| 条.款 | 事实与后果 | 定理 |
| --- | --- | --- |
| 73.1 | 受理并完成调查核实后应形成书面材料。未受理却称已完成受理后核实，结果待核。 | `safety_record_stages` |
| 73.1 | 超出本部门职责且需其他有关部门调查处理才转交。仅超出职责尚不充分。 | `safety_referral_conditions` |
| 73.2 | 举报事项涉及人员死亡，县级以上人民政府应组织核查处理。转交与组织核查可以同时触发。 | `safety_death_review` |
| 74.1 | 任何单位或个人均可向监管部门报告或举报事故隐患或安全生产违法行为，隐患无需达到重大程度。 | `safety_right_either_ground` |
| 75.1 | 居民委员会或村民委员会发现辖区内生产经营单位有上述任一情形，须向当地人民政府或有关部门报告。身份未确认则待核。 | `safety_local_discovery`、`safety_committee_unconfirmed` |
| 76.1 | 县级以上各级人民政府及其有关部门奖励报告重大事故隐患或举报安全生产违法行为的有功人员。仅报告一般隐患，即使有功也缺少列明事由。 | `safety_merit_required`、`safety_ordinary_hazard` |
| 78.2 | 监管部门对生产经营单位作出处罚决定后，在监管部门公示系统曝光的期限为7个工作日。缺计数且先后未被否定，结果待核。 | `safety_publication_window`、`safety_publication_missing`、`safety_publication_edges` |
| 87.1 | 生产经营单位发生生产安全事故，经调查确定为责任事故后，应查明事故单位责任并依法追究。对有关事项负有审查批准和监督职责的行政部门也须查明责任。部门身份待核不影响前一项。 | `safety_parallel_inquiries` |
| 88.1 | 任何单位和个人均不得阻挠或干涉依法开展的事故调查处理。尚未确定是否为责任事故，单独干涉也受禁止。 | `safety_inquiry_protection`、`safety_inquiry_before_finding` |

第78条第2款只查已公示事件的时序。按“后”从决定次日起算，按“内”包含第7个工作日。外部按适用日历统计至公示前一日已过的完整工作日。决定当天稍后公示计0，第6、7、8个工作日分别计5、6、7。第7个工作日结束后即使次日休息也已超期。若公示并非在决定之后却填入正数，结果待核。

举报不证明已受理、已处罚或已发生事故。有功、隐患等级、调查合法性和责任事故认定均需外部核实。未核定具体奖励办法、公益诉讼、失职追责或个案处罚。上述证明只涉及所列分句和判断。

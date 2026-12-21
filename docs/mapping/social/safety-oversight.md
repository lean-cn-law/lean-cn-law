## 处罚公开何时超期，事故定性前能否判断调查受到干扰？

模块 `CnLaw.Semantics.Social.SafetyOversight.ReportsAndInquiry`，命名空间 `CnLaw.Semantics.SafetyOversight.ReportsAndInquiry`。

[《中华人民共和国安全生产法》](https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml)（`cn_06_016`）采用[2021-06-10 修正、自 2021-09-01 施行的文本](https://www.jyg.gov.cn/yjj/zwxxgk/zc/zcfg/art/2025/art_82287695941c47e8979e05325f794859.html)。[2026-11-06 修改决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)自公布之日起施行，仅改本法第8条第1款，与所引条款无关。2026-12-19 核对应急管理部正文，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/安全生产法` 一致。

下表按条.款定位。每次只核同一事项。监管部门指负有安全生产监督管理职责的部门。未核定或证据有冲突的事实填未定。指定主体不符或不明时，对该主体的判断待核。否定仅说明所查条件不成立，不能推出免责。

仅第78条为新增条号，第73、87、88条各登记一项补充。转交、涉死亡举报核查、报告权、基层组织报告和奖励见[检查与举报](workplace-safety-reports.md)，部门责任调查和禁止阻挠、干涉的单项判断见[事故调查](accident-oversight.md)。

第73条第1款中，既有模型的 `investigated` 只问是否完成核查，本专题的 `verified` 还要求核查发生在受理之后。两者都不要求举报内容属实。对已确认的监管部门，若否认受理却确认核查，一般核查与未受理可以并存，书面材料义务为否。若确认的是受理后核查，证据冲突，结果待核。其余相同编码的结果一致，不能据此互换两个事实字段。

| 条.款 | 事实与后果 | 定理 |
| --- | --- | --- |
| 73.1 | 受理并完成调查核实后应形成书面材料。未受理却称已完成受理后核实，结果待核。 | `safety_record_stages`、`safety_record_after_acceptance` |
| 78.2 | 监管部门对生产经营单位作出处罚决定后，在监管部门公示系统曝光的期限为7个工作日。缺计数且先后未被否定，结果待核。 | `safety_publication_window`、`safety_publication_missing`、`safety_publication_edges`、`safety_publication_pending` |
| 87.1 | 生产经营单位发生生产安全事故，经调查确定为责任事故后，应查明事故单位责任并依法追究。对有关事项负有审查批准和监督职责的行政部门也须查明责任。部门职责未明不影响单位侧，是否失职不影响部门调查的触发。 | `safety_parallel_inquiries`、`safety_unit_and_department` |
| 88.1 | 任何单位和个人均不得阻挠或干涉依法开展的事故调查处理。定性待核时，第87条两项待核。仅阻挠或仅干涉均触及禁令，两种行为均无则否，其余待核。 | `safety_inquiry_before_finding`、`safety_protection_pending` |

第78条第2款只查已公示事件的时序。按“后”从决定次日起算，按“内”包含第7个工作日。外部按适用日历统计至公示前一日已过的完整工作日。决定当天稍后公示计0，第6、7、8个工作日分别计5、6、7。第7个工作日结束后即使次日休息也已超期。若公示并非在决定之后却填入正数，结果待核。

受理、处罚决定、调查合法性和责任事故认定均需分别核实。上述证明不判断失职追责或个案处罚。

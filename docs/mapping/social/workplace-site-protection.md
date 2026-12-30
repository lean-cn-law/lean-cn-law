## 现场防护措施是否落实，何时还须协调共同作业？

模块 `CnLaw.Semantics.Social.WorkplaceSafety.SiteProtection`，命名空间 `CnLaw.Semantics.WorkplaceSafety.SiteProtection`。

[《中华人民共和国安全生产法》](https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml)（`cn_06_016`）按[2021-06-10 公布、2021-09-01 施行的修正文本](https://www.chinamine-safety.gov.cn/zfxxgk/fdzdgknr/zcfg/fl_01/202106/t20210616_388646.shtml)定位。[2026-11-06 关于修改《中华人民共和国突发事件应对法》等十五部法律的决定](https://legalinfo.moj.gov.cn/pub/sfbzhfx/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)自公布之日起施行，对本法只改第8条第1款，与所引条款无关。2026-12-19 核对应急管理部文本及[第四次修正文本](https://nirp.chinacdc.cn/fsaqssjb/fswsfgbzsjb/fgsjb/flsjb/202611/P020261118556976283242.pdf)，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/安全生产法` 一致。

| 条款 | 生产经营单位的义务与核验边界 | 证明 |
| --- | --- | --- |
| 36(4) | 餐饮等行业使用燃气才触发本款义务。安装可燃气体报警装置后，保障正常使用尚未查明，缺项与否仍待核。若称未安装却已保障该装置正常使用，只将履行判断留待核实。 | `gas_alarm_trigger`、`gas_alarm_shortfall`、`gas_alarm_pending_trigger`、`gas_alarm_outside` |
| 42(2) | 首句逐处查生产经营场所和员工宿舍应设的出口、疏散通道。设有符合紧急疏散要求的设施且标志明显，仍须保持畅通。未判断第二句禁止的行为。 | `escape_route_requirements` |
| 44(1) | 仅查对从业人员的如实告知。已告知作业场所和岗位的危险因素与防范措施，漏告事故应急措施仍未满足要求。 | `worker_notice_contents` |
| 45 | 须向从业人员提供符合国家标准或者行业标准的劳动防护用品，并监督、教育其按使用规则佩戴、使用。适用标准与提供是否达标一并由外部核实。 | `protective_equipment_checks` |
| 47、45 | 配备防护用品与安全生产培训两项用途都须安排经费。即使都已安排，未提供达标用品仍不满足第45条。 | `safety_budget_purposes`、`funded_but_unsupplied` |
| 48 | 只计同一作业区域内开展生产经营活动的不同单位。“两个以上”含2，1不足，3也满足数量条件。可能危及对方生产安全才触发义务。数量未知且危险肯定时，触发待核。 | `shared_area_minimum`、`joint_work_threshold`、`joint_work_single_unit`、`joint_work_unverified_count` |
| 48 | 触发后须签订明确各自安全生产管理职责和应采取安全措施的协议，还须指定专职安全生产管理人员检查与协调。成员已确认却计0家，或仅1家却肯定存在同区单位间危险，两项输出均待核。 | `joint_work_obligations`、`joint_work_conflict`、`joint_work_nonmember` |

第36、48条分别输出义务是否触发、是否已触发且有缺项。两项措施均已落实时，即便触发未定，也能排除缺项。其余各行查所列要求是否满足，任一必要条件明确欠缺就不满足，全部成立才满足。每次核同一对象与时点，主体或对象不符或未核清时不判个案。单项证据冲突填未定。行业范围、危险可能性和履行事实由外部核定，不据此判处罚或免责。
### 第 45 条劳动防护用品义务与第 47 条经费安排义务的全域对照

模块末尾 `ProtectionAndBudgetBridge` 段对照 `personalProtection`（第 45 条第 1 款，门控 `scope` 确认时取 `supplied`、`supervised`、`educated` 三槽合取）与 `safetyBudget`（第 47 条第 1 款，同一门控确认时取两经费槽合取）的三值行为。两者共享同一适用范围门控：门控未确认成立时两模型一致返回 `.undetermined`；门控确认成立时第 45 条模型比第 47 条模型多合取第三行为条件 `z`，形成严格的包含关系（比既有只给固定槽位算例的 `funded_but_unsupplied` 更完整的全域刻画）。

本段新增 10 条纯定理（不改既有模型、定义或投影，不新增导入、覆盖分片或生成文件），覆盖全部 81 组四槽三值输入：

- 函数体展开与各自成立/否定双充要：`bridge_pp_reduce`、`bridge_sb_reduce`、`bridge_pp_established_and_negated_iff`、`bridge_sb_established_and_negated_iff`。
- 单调方向定理：`bridge_pp_established_implies_sb_established`（防护模型成立蕴含经费模型成立）与 `bridge_sb_negated_implies_pp_negated`（经费模型否定蕴含防护模型否定），两模型同时判成立的充要由 `bridge_pp_sb_both_established_iff` 给出。
- 防误读与分歧精确充要：`bridge_sb_established_pp_not_established_iff`（经费判成立但防护不成立，仅当门控与前两槽成立且第三槽 `z` 未成立）、`bridge_sb_established_pp_negated_iff`（经费成立而防护否定）、`bridge_sb_established_pp_undetermined_iff`（经费成立而防护待核）。说明「经费已安排」绝不等于「防护用品已达标提供并监督教育到位」，下游不能互相替代。

边界说明：定理中的共享变量 `x`、`y` 只数学对齐两个模型的第 2、3 参数槽，不主张「防护用品已提供/监督」与「对应经费已安排」是同一外部事实；`z` 只进入第 45 条模型（分别对应 `educated` 槽位对照），两模型版别键均为 `2021-09-01`。`safetyBudget` 模型本身不判断金额与实际支出，也不以经费安排推定实物履行。

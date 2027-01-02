## 安全检查发现问题后，谁应移送，谁应报告？

模块 `CnLaw.Semantics.Social.WorkplaceSafety.InspectionReports`，命名空间 `CnLaw.Semantics.WorkplaceSafety.InspectionReports`。

[《中华人民共和国安全生产法》](https://www.samr.gov.cn/tzsbj/zcfg/flfg/art/2021/art_d8ec5ba871464b49bfd0a0275bb57756.html)（`cn_06_016`）自 2002-11-01 施行。[2021-06-10 公布的修改决定](https://www.chinamine-safety.gov.cn/zfxxgk/fdzdgknr/zcfg/fl_01/202106/t20210616_388646.shtml)自 2021-09-01 施行。[2026-11-06 修改决定](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3959294.html)自公布之日起施行，仅修改本法第 8 条第 1 款，与所引条款无关。2026-12-19 核对市场监管总局文本，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/安全生产法` 一致。

每次只查同一事项。证据不足或相互矛盾的单项事实填未定。合取中有一项明确为否即不满足，择一条件有一项成立即可。否定只涉及所查要件，不推断免责。

| 条款 | 法律问题与边界 | 证明 |
| --- | --- | --- |
| 68 | 被检查单位负责人拒签，检查人员须记载并向负有安全生产监督管理职责的部门报告。只记载仍缺报告。签字缺失本身不证明拒签。 | `refusal_steps_missing` |
| 68、69、73(1) | 检查人员、检查部门、接收部门或受举报监管部门身份未确证时，各自的个案判断未定。 | `inspection_roles_unconfirmed` |
| 69 | 确需分别检查须互通情况。发现应由其他有关部门处理的安全问题时，对及时移送并记录备查的义务并列两种读法。 | `inspection_transfer_triggers`、`joint_inspection_referral_split` |
| 69 | 即使两种读法都要求移送，也不能推断对方已接受。接受移送的部门应及时处理，接受事实待核时该项未定。 | `transfer_without_receipt` |
| 73(1) | 受理且完成调查核实后须形成书面材料。职责范围外且需其他有关部门调查处理时须转交，无须先完成本部门调查。 | `complaint_written_after_check`、`complaint_referral_conditions` |
| 73(2) | 涉及死亡须由县级以上人民政府组织核查处理。转交与组织核查可同时触发。另查候选组织者是否为人民政府、是否达到县级，含县级。 | `fatal_report_organizer`、`referral_and_death_review` |
| 74(1) | 对事故隐患或安全生产违法行为，任何单位或个人均可向负有安全生产监督管理职责的部门报告或举报。 | `public_safety_grounds` |
| 75 | 居委会或村委会发现辖区内生产经营单位有任一上述问题，须向当地人民政府或有关部门报告。同一主体两类身份均确证或均未确证时未定。 | `committee_discovery_duty`、`committee_identity_unresolved` |
| 76 | 县级以上各级人民政府及其有关部门对报告重大事故隐患或举报安全生产违法行为的有功人员给予奖励。两条路径均须有功。只报告普通隐患且未举报违法，可有报告权及属地报告义务，仍不满足奖励事由。 | `safety_reward_routes`、`ordinary_hazard_no_reward` |

**第 69 条待法学复核。** 联合检查中无需分别检查，却发现应交未参检部门处理的问题。把“发现”引出的条件独立理解，移送和留档义务成立。把分号后的分别检查前提延伸到移送，该项不触发。[江城区应急管理局的学习材料](https://www.jiangcheng.gov.cn/yjjcyjgl/gkmlpt/content/0/618/post_618596.html)把移送放在分别检查下讲解，未明确排除联合检查。模型保留两项结果，不认定存在立法缺陷，也不推定禁止移送。

仅核表列环节。一般检查记录内容、整改签字与督促、公益诉讼、具体管辖、及时性标准、有功认定和奖励办法均不在证明范围。第 70 条的强制措施见[既有专题](workplace-safety-duties.md)。
### 第 74 条报告/举报权利事由与第 76 条奖励条件的跨条模型对照

模块末尾 `ReportRightAndRewardBridge` 段对照 `publicGround`（第 74 条第 1 款一般报告/举报权利事由，`.established` 表示隐患或违法事由至少一项成立，原模型结论明确「不要求隐患重大」）与 `rewardGround`（第 76 条第 1 款奖励条件，`(majorReport.or violationTip).and merit` 结构，额外要求有功槽 `b`）。第 74 条模型 `scopeNote` 明确「仅查权利事由，不认定举报属实、已受理或享有奖励」，本组定理把这一边界提升为全称可证命题。

10 条纯定理直接引用两个既有模型的 `expected`（零新增导入、零辅助函数、不改既有模型/定义/投影、不动覆盖分片或生成文件），覆盖全部 27 组三值输入（公式先经 Python 按强克莱尼语义枚举断言，再由 Lean `decide` 证成）：

- 展开与三态充要：`bridge_pg_reduce`、`bridge_rg_reduce`、`bridge_pg_established_and_negated_iff`、`bridge_rg_established_and_negated_iff`、`bridge_rg_undetermined_iff`。
- 跨模型结构与单调关系：`bridge_rg_eq_pg_and_b`（奖励输出 = 权利事由输出与 `b` 的合取）、`bridge_rg_established_implies_pg_established`（奖励成立蕴含权利事由成立）。
- 防误读与待核边界：`bridge_pg_established_rg_negated_iff`（权利事由成立而奖励否定 iff `b = .negated`）、`bridge_pg_established_rg_undetermined_iff`（权利事由成立而奖励待核 iff `b = .undetermined`）、`bridge_pg_undetermined_rg_not_established`（权利事由待核时奖励绝不判成立）。下游不能把「有权报告或举报」直接等同于「满足奖励条件」。

口径披露：共享变量 `x`、`y` 只数学对齐两模型的第 1、2 参数槽，**不主张第 74 条「事故隐患」与第 76 条「重大事故隐患」外延相同**（后者窄于前者，`publicGround` 原模型 `conclusion` 也明确不要求重大），亦不主张「存在违法行为」与「举报违法行为的事实槽」法律事实自动同一；`b` 仅进入 `rewardGround` 作 `merit` 有功条件槽，第 74 条模型完全不读取 `b`。两模型版别键均为 `2021-09-01`。第一槽的口径不同：第 74 条模型输入的是「存在事故隐患」（状态事实，不要求重大），第 76 条模型输入的是「已报告重大事故隐患」（报告行为事实）；「隐患存在」与「报告行为」是两类不同法律事实，模型不把二者等同，也不由隐患存在推导出已报告。

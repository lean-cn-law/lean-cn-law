# 行刑移送双规定与反向衔接形式化映射（2020 国务院令第 730 号 × 高检发释字〔2021〕4 号）

- **模块路径**：`CnLaw/Semantics/Administrative/AdministrativePenalty/AdminCriminalTransferLinkage.lean`
- **命名空间**：`CnLaw.Semantics.Administrative.AdministrativePenalty.AdminCriminalTransferLinkage`
- **主法源**：《行政执法机关移送涉嫌犯罪案件的规定》（2020-08-07 国务院令第 730 号修订，待登记标识 `sc_decree_730_2020`）；《最高人民检察院关于推进行政执法与刑事司法衔接工作的规定》（`高检发释字〔2021〕4号`，2021-09-06 施行，废止 2001 旧规，待登记标识 `gaojian_2021_4`）

## 一、核心规则与定理映射表

| 法条范围 | 核心模型与定理 | 法学含义与核验边界 |
| :--- | :--- | :--- |
| 国务院第 3 条 | `art3TransferRequired`、`art3_transfer_required_iff` | 一般违法达追诉标准涉嫌犯罪必须移送；2020 新增第 2 款确立知识产权领域“犯罪合理嫌疑需公安进一步取证”移送门槛 |
| 国务院第 5、8、9 条 | `art5TransferApprovalCompliant`、`art8PoliceReviewAndFiling`、`art9ReconsiderationAndSupervision`、`art5_art8_art9_timing_bounds` | 专案组 `>= 2` 人、3 日审批、24 小时移送；公安 3 日审查；不予立案后 3 日复议、3 日复议决定、3 日建议检察监督 |
| 国务院第 11 条 | `art11NoFineSubstitutionAndOffset`、`art11_no_fine_sub_and_offset_iff` | 严禁以行政处罚替代移送；移送前已作之警告/停产停业/暂扣吊销许可执照决定不停止执行；已缴罚款依法折抵罚金 |
| 最高检第 7–9、13、16 条 × 国务院第 10、13、18–19 条 | `sppArt7ForwardSupervision`、`sppArt8ReverseLinkage`、`dutyCrimeReferralAndSevenDayDeadlines`、`spp_bidirectional_and_deadlines_verified` | 正向检察意见监督与通知公安；不起诉后 3 日内反向移送行政处罚检察意见（两个月回复期不作 60 天近似）；公职人员职务违法犯罪移送监察/检察机关；7 日书面回复与信息共享平台录入期限 |

## 二、规范边界声明

- 本模块仅刻画两部现行规范的程序门槛、法定时限与双向衔接逻辑，不替代具体罪名追诉标准或行政处罚要件之实体认定。
- 三值强克莱尼判定函数中，未定值仅在可能决定当前输出时保持待查，不被静默坍缩为否定（强克莱尼并非刑事证明标准）。
